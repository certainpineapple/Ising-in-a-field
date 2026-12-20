"""Collect the source and citation locations of every bibliography entry."""
import csv
from pathlib import Path
import re
import io
import sys

P = Path(__file__).resolve().parents[1]
INDEX = P / 'catalogue' / 'references.tsv'
ITEM = re.compile(r'\\bibitem\{([^}]+)\}(.+?)(?=\\bibitem|\\end\{thebibliography\}|\\input\{|\Z)', re.S)
CITE = re.compile(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}')
URL = re.compile(r'\\(?:href|url)\{([^}]+)\}|\\arc\{([^}]+)\}')


def papers():
    with (P / 'catalogue' / 'papers.tsv').open(encoding='utf-8-sig') as src:
        return list(csv.DictReader(src, delimiter='\t'))


def locate(path, tex, m):
    return path.relative_to(P).as_posix() + ':' + str(1 + tex.count('\n', 0, m.start()))


def references(slug):
    items, sites = {}, {}
    for f in sorted((P / 'papers' / slug).glob('*.tex')):
        tex = f.read_text(encoding='utf-8')
        for m in ITEM.finditer(tex):
            key, value = m.groups()
            urls = []
            for link, arxiv in URL.findall(value):
                url = 'https://arxiv.org/abs/' + arxiv if arxiv else link
                urls.append(re.sub(r'\\([%#&_])', r'\1', url))
            if key in items:
                raise ValueError((slug, 'duplicate entry', key))
            items[key] = (locate(f, tex, m), urls)
        for m in CITE.finditer(tex):
            for key in m[1].split(','):
                sites.setdefault(key.strip(), []).append(locate(f, tex, m))
    if not items or set(items) != set(sites):
        raise ValueError((slug, 'citation mismatch', set(items) ^ set(sites)))
    for key, (source, urls) in sorted(items.items()):
        yield key, source, urls, sorted(set(sites[key]))


def table():
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator='\n', delimiter='\t')
    out.writerow(['paper', 'slug', 'cite_key', 'bibliography', 'links', 'citation_locations'])
    for i, row in enumerate(papers(), 1):
        slug = row['稿号']
        for key, loc, urls, sites in references(slug):
            out.writerow([row['专题'] + f'{i:02}', slug, key, loc, ' '.join(urls), ' '.join(sites)])
    return buf.getvalue()


if __name__ == '__main__':
    data = table()
    if '--check' in sys.argv:
        if INDEX.read_text(encoding='utf-8') != data:
            raise SystemExit('Rebuild catalogue/references.tsv with python tools/references.py')
    else:
        INDEX.write_text(data, encoding='utf-8', newline='\n')
    print(len(data.splitlines()) - 1, 'bibliography entries with citation locations')
