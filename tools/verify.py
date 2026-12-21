"""Check the distributed papers with --build-logs after a local rebuild, or without it on a clean checkout."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re

import pymupdf as pdf

from volume import FRONT, TOC_PAGE
from references import P, INDEX, table, papers, references

CREDIT = 'prepared by Xiang-Jian Hou with advice from Ying-Hai Wu'
PDF = P / 'output' / 'pdf'
GUIDE_BASE = 'https://github.com/certainpineapple/Ising-in-a-field/blob/main/output/pdf/'


def check(ok, *messages):
    if not ok:
        raise ValueError(messages)


def read(path):
    return path.read_text(encoding='utf-8')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def links(doc):
    return Counter(item['uri'] for page in doc for item in page.get_links()
                   if item['kind'] == pdf.LINK_URI)


def normalized(value):
    return ''.join(value.split())


def built_pair(slug, keys):
    from build import source_hash
    signature = source_hash(P / 'papers' / slug)
    pair = []
    for lang in ('en', 'zh'):
        name = slug + '-' + lang
        log = json.loads(read(P / 'logs' / (name + '-build.json')))
        check(log['name'] == name and not log['warnings'], name, 'compiler')
        check(signature == log['source'], name, 'source digest')
        check(log['sha256'] == digest(PDF / (name + '.pdf')), name, 'file digest')
        check(set(log['keys']) == keys == set(','.join(log['cites']).split(',')), name, 'bibliography')
        pair.append(log)
    for k in ('order', 'keys', 'labels', 'cites'):
        check(pair[0][k] == pair[1][k], slug, k)


def edition(slugs, urls, lang, build_logs):
    book_path = PDF / ('Ising-' + lang + '.pdf')
    guide_path = PDF / 'overview' / ('Ising-results-' + lang + '.pdf')
    topics = {r['稿号']:r['专题'] for r in papers()}
    files = [PDF / (slug + '-' + lang + '.pdf') for slug in slugs]
    with pdf.open(guide_path) as guide:
        check(len(guide) == FRONT and not guide.metadata['author'], guide_path)
        check(links(guide) == Counter(GUIDE_BASE + f.name for f in files), lang, 'guide links')
    pos = FRONT
    external = Counter()
    with pdf.open(book_path) as book:
        check(not book.metadata['author'] and len(book.get_toc()) >= len(slugs), book_path)
        check(normalized(CREDIT) in normalized(book[0].get_text()), lang, 'cover')
        toc = {entry.get('page') for page in (book[i] for i in range(1, FRONT)) for entry in page.get_links()}
        for slug, path in zip(slugs, files):
            with pdf.open(path) as paper:
                home = TOC_PAGE[topics[slug]]
                check(pos in toc and pos in {a.get('page') for a in book[home].get_links()}, lang, slug, 'contents')
                check(all(any(link.get('page') == home for link in book[j].get_links())
                          for j in range(pos,pos+len(paper))), lang, slug, 'return links')
                check(not paper.metadata['author'], path, 'author field')
                actual = links(paper)
                check(urls[slug] <= set(actual), path, urls[slug] - set(actual))
                external.update(actual)
                text = []
                for j, page in enumerate(paper):
                    src = page.get_text().strip()
                    check(src and '\ufffd' not in src, path, j + 1, 'text')
                    check(src in book[pos + j].get_text(), path, j + 1, 'volume text')
                    text.append(src)
                check(normalized(CREDIT) in normalized(''.join(text)), path, 'contributions')
                pos += len(paper)
        check(pos == len(book) and links(book) == external, lang, 'volume length or links')
    if build_logs:
        log = json.loads(read(P / 'logs' / ('volume-' + lang + '.json')))
        check(log['sha256'] == digest(book_path), lang, 'volume digest')
        check([x['sha256'] for x in log['articles']] == [digest(f) for f in files], lang, 'article digests')
    print(lang, len(files), 'papers,', pos, 'pages including contents,', sum(external.values()), 'external links')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-logs', action='store_true', help='also verify fresh local compilation and calculation logs')
    args = parser.parse_args()
    entries = papers()
    slugs = [p['稿号'] for p in entries]
    codes = [p['编号'] for p in entries]
    check(len(slugs) == len(set(slugs)) == len(set(codes)) == 34, 'catalogue')
    check(set(slugs) == {p.parent.name for p in (P/'papers').glob('*/main.tex')}, 'paper directories')
    check(sorted(int(c[1:]) for c in codes) == list(range(1,len(slugs)+1)), 'article numbers')
    check([s['专题'] for s in entries] == sorted(s['专题'] for s in entries), 'group order')
    check(all(re.fullmatch(r'[A-E][0-9]{2}', code) and code[0] == row['专题']
              for code, row in zip(codes, entries)), 'paper identifiers')
    check(table() == read(INDEX), 'outdated bibliography index')
    check(CREDIT in read(P / 'README.md') and CREDIT in read(P / 'AI_CONTRIBUTIONS.md'), 'credits')
    for f in P.glob('*.md'):
        for loc in re.findall(r'\]\(([^)]+)\)', read(f)):
            if '://' not in loc:
                check((P / loc.partition('#')[0]).exists(), f, loc)
    urls = {}
    for slug in slugs:
        refs = list(references(slug))
        urls[slug] = {u for _, _, targets, _ in refs for u in targets}
        if args.build_logs:
            built_pair(slug, {k for k, _, _, _ in refs})
    records = P / 'checks' / 'hankel' / 'hashes.txt'
    for line in read(records).splitlines()[2:]:
        expected, name = line.split()
        check(digest(records.parent / 'data' / name) == expected.lower(), name, 'input digest')
    if args.build_logs:
        results = json.loads(read(P / 'logs' / 'checks.json'))['results']
        tests = {path.relative_to(P / 'checks').as_posix() for path in (P / 'checks').glob('*/*.py')}
        check(len(tests) == len(results) and tests == {r['test'] for r in results}, 'check inventory')
        for r in results:
            check(r['exit'] == 0 and r['sha256'] == digest(P / 'checks' / r['test']), r['test'])
    for lang in ('en', 'zh'):
        edition(slugs, urls, lang, args.build_logs)
    print('OK')


if __name__ == '__main__':
    main()
