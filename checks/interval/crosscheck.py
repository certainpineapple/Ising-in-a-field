"""Compare integer coefficients through independent regeneration and check every table row."""
from pathlib import Path
import json,re
from fractions import Fraction
here=Path(__file__).resolve().parent
data=lambda f:json.loads((here/f).read_text(encoding="utf-8"))
a=data("lattice.json"); b=data("results.json")
for k in ["rows","R"]:
    assert a[k]==b[k], k
rates=(here.parents[1]/'papers/interval/rates.tex').read_text(encoding='utf8')
table=[l.strip()[:-2] for l in rates.splitlines() if re.match(r'^\d+&\d+&0\.',l)]
info=data("bounds.json")
assert len(info)==len(table)==7
cnt=0
for r,line in zip(info,table):
    assert '{d}&{N}&{Li_K:.6f}&{U:.6f}&{alg_K:.6f}&{trial_y:.3f}&{trial_K:.6f}'.format(**r)==line,line
    assert len(r["intervals"])==r["N"]
    for v in r['intervals']:
        assert 0 <= Fraction(v['upper'])-Fraction(v['lower']) <= Fraction(1,10**14)
        cnt+=1
print('Rows at d =',list(a["rows"]),'matched. Seven displayed lines and',cnt,'interval widths verified.')
