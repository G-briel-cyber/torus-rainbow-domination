# 环面红蓝布灯 / Two-rainbow domination on a torus

[English proof](PROOF.md) · [Main formal theorems](Rainbow.lean) · [Axiom audit](Audit.lean)

**问题。** 在上下、左右均相连的 `m × n` 方格上放红、蓝灯；一个格子可以同时放两色。每个没放灯的格子必须在四邻居中看到两种颜色。`γ(m,n)` 是总灯数的最小值。

令 `t = ⌈2m/3⌉`。对于 `m,n ≥ 3`，本项目研究的定理是：

> **⌈nt/2⌉ ≤ γ(m,n) ≤ ⌊(n+2)t/2⌋。**

原作者已证左侧下界。[Brezovnik、Rupnik Poklukar、Žerovnik 的期刊论文](https://doi.org/10.26493/1855-3974.3168.74d)第 14 页第 5 节问误差是否只依赖宽度。上界以一个无限圆筒上的单双列构造和两列接缝修补给出肯定回答。

**常数的含义。** 这给出保证够用的 `C(m)=t`，不是 `supₙ[γ(m,n)−nt/2]` 的精确公式。对每个宽度，另有无穷多种长度恰好达到下界。例如 `γ(7,84k)=210k`（`k≥1`），这是这些单独尺寸的精确最优值。宽度 5 的已知公式 `γ(5,n)=2n` 也说明一般误差上限并非总是最优，见原论文表 1 及[原始文献](https://doi.org/10.1016/j.dam.2014.01.027)。

## 直接阅读或复核

- 双击 **打开证明.html**：中文推导、交互棋盘和逐格检查，无需联网或装软件。
- 本机 Windows 双击 **双击核验Lean.cmd**：看到 **PASS**（通过）表示机器核验结束；程序使用上级工作区的官方便携版 Lean，或 PATH 中的 `lake`。
- 已装有 [Lean / elan](https://lean-lang.org/install/) 的其他机器：在本目录执行 `lake build`、`lake env lean Audit.lean`。版本固定为 **Lean 4.12.0**，不需要 mathlib 或第三方 Lean 包。
- `python verify.py` 复算有限样例；`python verify.py 7 84 --print` 打印具体棋盘。有限样例不是一般定理的证明。
- `note.tex` 为英文手稿；**查新记录.md** 区分原有结果、当前推导和检索范围。`BRZ-original.pdf` 为独立作者发表的原论文，版权归其作者，许可 CC BY 4.0，未修改。

## Formal statement and scope

`Rainbow.Valid` models four colour choices (empty, red, blue, both), through a doubly periodic labelling of the integer grid. Its local predicate uses the four axis neighbours. `Rainbow.gamma` takes the minimum over **all** admissible labellings, not only over the configurations produced by this construction. Integer division avoids rounding ambiguity.

| Lean declaration | Meaning |
|---|---|
| `Rainbow.lower` | Lower bound for every valid labelling, rederived by counting |
| `Rainbow.upper` | Explicit labelling on every torus with the claimed cost |
| `Rainbow.torus_bounds` | Both rounded bounds for the actual minimum |
| `Rainbow.bounded_gap` | The additive gap from the unrounded baseline, in doubled integer units |
| `Rainbow.exact_when_fits` | Exact optimal value at the sufficient periods specified by `Fits` |
| `Rainbow.exact_seven_series` | `γ(7,84k)=210k` for every positive integer `k` |

The optional twisted-seam and finite-state sections in the English note are paper proofs; they are not part of the formalization here. The code does not claim to compute the least error allowance at each width. Source files contain no placeholder proofs. `Audit.lean` lists the axioms actually used by the top-level results. Mathematical priority and independent review are separate from a passing Lean check. The derivation, software, and formalization were prepared with an AI assistant.
