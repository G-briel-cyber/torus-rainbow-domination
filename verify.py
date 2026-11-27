"""Exact, dependency-free construction and checker (Python 3.10+).

Default: a deterministic validation suite. Example: python verify.py 7 84
With --print, display the whole certificate; R and B are the two singletons,
* is both, . is empty. Rows wrap vertically and columns wrap horizontally.
No search or optimization is needed to generate a certificate.
"""
from argparse import ArgumentParser
from math import lcm


def twice_slope(m):
    return (2*m + 2)//3


def safe_period(m):
    t = twice_slope(m)
    return 2*m if t % 2 == 0 else lcm(2*m, 2*(t+1))


def cylinder(m, row, col):
    t = twice_slope(m)
    s = (2*row + col) % (2*m)
    a, rem = divmod(s, 3)
    if rem:
        return 0
    H = t + (t % 2)
    height = a + t*((col-a)//H)
    return 1 << (height % 2)


def make_grid(m, n, seam=None, *, repair=True):
    """seam[u] is the row in column 0 adjacent to row u in column n-1."""
    if min(m, n) < 3:
        raise ValueError('Both cycle lengths must be at least 3')
    if seam is None:
        seam = range(m)
    if sorted(seam) != list(range(m)):
        raise ValueError('Not a matching')
    grid = [[cylinder(m, r, j) for j in range(n)] for r in range(m)]
    if repair:
        for u, v in enumerate(seam):
            grid[u][n-1] |= cylinder(m, v, -1)
            grid[v][0] |= cylinder(m, u, n)
    return grid


def check(grid, seam=None):
    """Inspect only the graph and the proposed labels, not the construction."""
    m, n = len(grid), len(grid[0]); seam = tuple(range(m) if seam is None else seam)
    if sorted(seam) != list(range(m)) or min(m, n) < 3:
        raise ValueError('Invalid graph parameters')
    inv = {v: u for u, v in enumerate(seam)}
    weight = 0
    for i, row in enumerate(grid):
        if len(row) != n:
            raise ValueError('Not rectangular')
        for j, label in enumerate(row):
            if label not in (0, 1, 2, 3):
                raise ValueError('Invalid cell label')
            weight += (0, 1, 1, 2)[label]
            if label:
                continue
            left = row[j-1] if j else grid[inv[i]][n-1]
            right = row[j+1] if j+1 < n else grid[seam[i]][0]
            visible = grid[(i-1) % m][j] | grid[(i+1) % m][j] | left | right
            if visible != 3:
                raise ValueError(f'Undominated cell (row {i}, column {j})')
    return weight


def bounds(m, n):
    t = twice_slope(m)
    return (t*n+1)//2, t*(n+2)//2


def suite():
    cases = 0; exact = 0
    for m in range(3, 31):
        reflected = [(1-r) % m for r in range(m)]
        for n in range(3, 53):
            lo, hi = bounds(m, n)
            for seam in (None, reflected):
                weight = check(make_grid(m, n, seam), seam)
                if not lo <= weight <= hi:
                    raise AssertionError((m, n, weight, lo, hi))
            cases += 1
        n = safe_period(m)
        weight = check(make_grid(m, n, repair=False))
        if 2*weight != twice_slope(m)*n:
            raise AssertionError((m, n, weight))
        exact += 1
    print(f'{cases} ordinary + {cases} reflected seam certificates valid.')
    print(f'{exact} whole periods attained the lower bound without seam repair.')
    print('7 x 84 certificate: weight', check(make_grid(7, 84)), '; lower bound 210.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('m', nargs='?', type=int); p.add_argument('n', nargs='?', type=int)
    p.add_argument('--print', action='store_true', dest='display')
    args = p.parse_args()
    if args.m is None and args.n is None:
        suite()
    elif args.n is None or min(args.m, args.n) < 3:
        p.error('Give both m and n, each at least 3')
    else:
        grid = make_grid(args.m, args.n); w = check(grid)
        lo, hi = bounds(args.m, args.n)
        print(f'{args.m} x {args.n}: lower {lo}; constructed {w}; theorem upper {hi}.')
        if w == lo:
            print('Optimal: this construction attains the lower bound.')
        if args.display:
            for row in grid:
                print(''.join('.RB*'[v] for v in row))
