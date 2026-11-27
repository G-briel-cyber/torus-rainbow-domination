# A bounded additive gap for two-rainbow domination on toroidal grids

An AI-assisted research note, with a locally kernel-checked Lean proof. This page concerns the ordinary untwisted torus. The English [LaTeX note](note.tex) also discusses extensions. The [original paper](https://doi.org/10.26493/1855-3974.3168.74d) is by S. Brezovnik, D. Rupnik Poklukar and J. Žerovnik.

**Theorem.** Let $m,n\ge3$, and set $t=\lceil2m/3\rceil$. Write $\gamma(m,n)$ for the minimum total number of colours of a two-rainbow dominating labelling of $C_m\square C_n$. Then

$$\left\lceil nt/2\right\rceil\ \le\ \gamma(m,n)\ \le\ \left\lfloor(n+2)t/2\right\rfloor.$$

The lower bound is the authors' Proposition 3.4. The upper bound answers the fixed-width question on p. 14, §5: the error from $nt/2$ is at most $t$, independent of $n$. This does **not** assert that $t$ is the best additive constant. The new slope is needed for $m\equiv1\pmod 3$; the authors' bounds already imply bounded excess in the other two cases. Taking unions of colours when modifying boundary columns also appears in their paper.

### The infinite cylinder

Use coordinates $(i,j)\in(\mathbb Z/m\mathbb Z)\times\mathbb Z$. Give the cell phase $s=(2i+j)\bmod 2m$, taking representatives from $0$ to $2m-1$. Put one light at the phases $0,3,\ldots,3(t-1)$. Even columns have $\lceil t/2\rceil$ lights, and odd columns $\lfloor t/2\rfloor$, since a column traverses once the residues of its parity.

The marked phases have cyclic gaps 3, except possibly the wrap gap, which is 1, 2 or 3. Pair each marked cell with a successor of the next marked phase as follows (coordinates are row, column):

| Phase gap | Successor displacement | Blank offsets covered from both ends |
|---|---|---|
| 3 | (1,1) | (1,0) and (0,1) |
| 2 | (0,2) | (0,1) |
| 1 | (0,1) | none |

The table covers every blank: one past an occupied phase, look left for the predecessor; two past it, look one row up. The maps between successive phase classes are translations and increase the column strictly. The occupied cells therefore form disjoint bi-infinite successor paths, which can be coloured red and blue alternately. Each blank sees both colours.

For a computable choice, set $H=t+(t\bmod2)$. At phase $3a$ use the parity of the integer

$$h=a+t\left\lfloor(j-a)/H\right\rfloor.$$

At a non-wrap step $a,j$ both increase by 1. At the wrap, $a$ goes from $t-1$ to 0 and $j-a$ increases by $H$. Thus each successor raises $h$ by 1, even across the wrap.

### Closing the horizontal seam

Keep columns $0$ through $n-1$ and join their endpoints. At each row add the colours in exterior column $-1$ to column $n-1$, and the colours in column $n$ to column 0. A still-empty cell at either boundary retains all the colours it previously saw. Total cost is at most the cylinder cost in columns $-1,\ldots,n$: these alternate, starting at the smaller count, and sum to $\lfloor(n+2)t/2\rfloor$. This proves the upper bound.

If $2m\mid n$ and either $t$ is even or $2H\mid n$, the explicit colouring already matches across the seam, and $\gamma(m,n)=nt/2$. For instance $m=7$, $t=5$, $H=6$ gives $\gamma(7,84k)=210k$ for every positive $k$.

### Rechecking

The top-level statement is [`Rainbow.torus_bounds`](Rainbow.lean); the definition of an admissible labelling is in [`Rainbow/Base.lean`](Rainbow/Base.lean). The package also proves the lower bound from the local rule. Run `lake build` followed by `lake env lean Audit.lean` with the pinned toolchain. The audit rejects any axiom besides `propext`, `Classical.choice`, `Quot.sound`. A proof-check does not establish scholarly priority; we welcome references and corrections.
