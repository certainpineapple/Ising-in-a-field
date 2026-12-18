"""Higher-order checks of the boundary equation with integer or modular arithmetic."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from check_activity import ROOT, evaluate, require


def run(order, modulus=0):
    # Scale x by b^2 for Y=a/b. Each marked subset in the update contributes
    # a^(2-k) (b-a)^k where k is its size, also when some marks repeat.
    a, b = 9, 25
    bits = order.bit_length()
    memo = {}
    j = [1]

    def source(n, s):
        if len(s) > n:
            return 0
        add0, add1 = 0 not in s, 1 not in s
        base = m(n, s)
        if not (add0 or add1):
            return b*b*base
        if add0 and add1:
            v = a*a*base
            if len(s) < n:
                v += a*(b-a)*(m(n, tuple(sorted(s+(0,)))) + m(n, tuple(sorted(s+(1,)))))
            if len(s)+2 <= n:
                v += (b-a)**2*m(n, tuple(sorted(s+(0, 1))))
            return v
        extra = 0 if len(s) == n else m(n, tuple(sorted(s+((0 if add0 else 1),))))
        return b*(a*base+(b-a)*extra)

    def m(n, s):
        if not s:
            return int(n == 0)
        k = len(s)
        if k > n:
            return 0
        # Store an injective integer key to avoid retaining millions of tuples.
        key = n
        for i in s:
            key |= 1 << (bits + (2*i-1 if i > 0 else -2*i))
        value = memo.get(key)
        if value is not None:
            return value
        for p in range(1, k):
            if s[p]-s[p-1] > n-k+1:
                v = sum(m(i, s[:p])*m(n-i, s[p:]) for i in range(p, n-k+p+1))
                break
        else:
            if s[0] > n:
                v = m(n, tuple(-n+s[0]-t for t in reversed(s)))
            elif s[-1] < -n:
                v = m(n, tuple(t-s[-1]-n for t in s))
            else:
                t = tuple(i+1 for i in s if i)
                v = source(n-1, t)
                if 0 not in s:
                    v += m(n, t)
                for i in range(1, n-k+1):
                    v -= j[i]*m(n-i, s)
        if modulus:
            v %= modulus
        memo[key] = v
        return v

    d = [0]
    rows = json.loads((ROOT / "data/pressure46.json").read_text(encoding="utf-8"))["rows"]
    for n in range(1, order+1):
        value = source(n-1, ())
        j.append(value % modulus if modulus else value)
        value = n*j[n]-sum(d[i]*j[n-i] for i in range(1, n))
        d.append(value % modulus if modulus else value)
        reference = evaluate(rows[n], a, b, 2*n)
        require(d[n] == (reference % modulus if modulus else reference), ("order", n))
    entries = len(memo)
    memo.clear()
    ds = [str(v*pow(b, -2*i, modulus) % modulus if modulus else Fraction(v, b**(2*i)))
          for i, v in enumerate(d)]
    return {"order": order, "modulus": modulus, "stored_moments": entries, "d": ds}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    target = ROOT / "output/checks/step.json"
    report = {"Y": "9/25", "exact": run(13), "modular": run(17, 1000003)}
    if args.write:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8", newline="\n")
    require(report == json.loads(target.read_text(encoding="utf-8")), "report mismatch")
    for mode in ("exact", "modular"):
        data = report[mode]
        print(mode, data["order"], data["stored_moments"], data["d"][-1])
