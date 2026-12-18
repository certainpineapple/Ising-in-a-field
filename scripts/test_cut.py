"""Check the geometric separator and the support of its conditional law."""
import unittest


def cuts(n, a=(0,)):
    i = len(a)
    if i == n:
        yield a
        return
    for d in range(int(a[-1] > i - 1), 3 - int(a[-1] < i - 1)):
        yield from cuts(n, a + (a[-1] + d,))


def separates(a):
    n = len(a)
    blocked = {(i, j+1) if j < i else (2*i-1-j, i)
               for i, j in enumerate(a, 1)}
    frontier = {(i, 1) for i in range(1, n+1)} - blocked
    seen = blocked | frontier
    while frontier:
        x, y = frontier.pop()
        if x == 1:
            return False
        for u, v in ((x-1,y),(x+1,y),(x,y+1),(x,y-1)):
            if 1 <= u <= n and 1 <= v <= n and (u,v) not in seen:
                seen.add((u,v))
                frontier.add((u,v))
    return True


class SeparatorTest(unittest.TestCase):
    def test_geometry(self):
        self.assertFalse(separates((0,2,2)))
        for n in range(1, 10):
            for a in cuts(n):
                self.assertTrue(separates(a), a)

    def test_support(self):
        for i in range(1, 65):
            w = 2*i-1
            for a in range(w):
                for b in range(w+2):
                    length = min((a+1)*(w+2), (b+1)*w) - max(a*(w+2), b*w)
                    if length > 0:
                        self.assertLessEqual(int(a>i-1), b-a)
                        self.assertLessEqual(b-a, 2-int(a<i-1))
