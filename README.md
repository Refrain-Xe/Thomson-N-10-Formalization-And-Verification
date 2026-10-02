# Thomson 问题 N = 10：奠基仓库（Lean 挑战＋数值复现）

十个电子在单位球面上按库仑势排斥，求总静电能最小的构型——这是 Thomson 问题中
尚未解决的 `N = 10` 情形。本仓库是该证明工程的**奠基阶段**产物：固定命题（Lean
挑战文件）、复现参考数值（Python），以及攻坚路线（notes）。**命题本身尚未证明**：
挑战文件中的四条定理全部以 `sorry` 结尾。

- 命题（`formal/lean/ComparatorChallenges/ThomsonN10.lean`）：`thomson_ten_M0`、
  `thomson_ten_M1`、`thomson_ten`、`thomson_ten_unique`。
- 数值（`numerics/`）：`optimize.py`（多起点全局优化）、`family.py`（D4d 族一维优化）、
  `energy.py`（能量函数）。
- 路线（`notes/strategy.md`）：三点 SDP 上界 → slab 分裂 → 管状邻域＋刚性论证。

## 定理陈述

设 `S² ⊂ ℝ³` 为单位球面，`x = (x₁, …, x₁₀)` 是 `S²` 上十个两两不同的点，其库仑能量为

    E(x) = Σ_{1≤i<j≤10} 1 / ‖xᵢ − xⱼ‖。

固定在 `ComparatorChallenges/ThomsonN10.lean`（命名空间 `ThomsonN10`）中的四条命题是：

1. **M0（平凡基线）** `thomson_ten_M0`：对每个可采纳构型 `x`，`E(x) ≥ 45/2 = 22.5`
   （共 `C(10,2) = 45` 对，每对距离至多 `2`）。
2. **M1（第一阶段目标）** `thomson_ten_M1`：`E(x) ≥ 517/16 = 32.3125`（两点/平均化型
   下界，先于三点半定机制；仍比猜测最优低 `0.404…`）。
3. **主目标** `thomson_ten`：存在 `z ∈ (0,1)` 使得 `gyroSqDip z` 是全局能量最小者。
4. **唯一性** `thomson_ten_unique`：任何全局最小者在 `ℝ³` 的线性等距变换与点的重排
   之下等于某个 `gyroSqDip z`（`z ∈ (0,1)`）；全局最优以"∀ y, E x ≤ E y"为假设。

## 猜测最优构型与参考能量

猜测的最优构型是 **D4d 陀螺四方双棱锥（gyroelongated square bipyramid）**：两个边长为
`√2·√(1−z²)` 的正方形位于高度 `±z`、半径 `√(1−z²)` 处，相对扭转 `π/4`，外加南北两极。
`gyroSqDip z` 的精确定义（索引 0–3 上方正方形，角 `π/4 + kπ/2`；索引 4–7 下方正方形，
角 `kπ/2`；索引 8、9 为两极）见挑战文件，其 Python 对应物见 `numerics/energy.py`。

数值参考值（`numerics/optimize.py` 与 `numerics/family.py` 在本机复现，64 个随机起点
全部收敛到同一极小盆）：

| 量 | 值 |
|---|---|
| 族最优参数 `z*` | ≈ 0.4226874241 |
| 猜测最小能量 `E(gyroSqDip z*)` | ≈ 32.7169494601 |
| 与文献参考值 32.71694946 之差 | < 1.5e-10 |

族能量的闭式（七个距离型：方形边 8 条、方形对角线 4 条、跨方形近/远各 8 对、
方形-近极 8 对、方形-远极 8 对、极-极 1 对，`r = √(1−z²)`）：

    E(z) = 2(2√2+1)/r + 8/√(r²(2−√2)+4z²) + 8/√(r²(2+√2)+4z²)
           + 8/√(2−2z) + 8/√(2+2z) + 1/2，

`z*` 由驻性方程 `dE/dz = 0` 刻画（`numerics/family.py` 输出驻性残差 0）。

## 两阶段验收标准

**第一阶段（严格数值，本仓库已具备）**

1. `python3 numerics/optimize.py` 退出码为 0：≥ 40 个随机起点的多起点优化找到的最优
   能量满足 `|E_best − 32.71694946| < 1e-6`（脚本内 `assert`，不满足即 `sys.exit(1)`），
   并把最优坐标以 17 位精度写入 `numerics/reference_config.json`。
2. `python3 numerics/family.py` 退出码为 0：`gyroSqDip` 族一维优化的 `z*`、`E(z*)` 与
   全局优化器输出一致（能量差 < 1e-9，成对距离谱一致 < 1e-6，闭式交叉核对 < 1e-9）。

**第二阶段（Lean 证明，未来运行）**

3. `bash formal/lean/scripts/check.sh` 打印 `DONE`：钉哈希（`SHA256SUMS.txt` 钉好后）、
   禁 token 扫描、构建（挑战文件恰好 4 个 `declaration uses sorry` 警告、解文件 0 个）、
   公理检查（仅 `propext, Classical.choice, Quot.sound`）、语句逐字比对；随后
   `bash formal/lean/scripts/negative-control.sh` 打印 `NEGATIVE CONTROL OK`。
   工具链 `leanprover/lean4:v4.34.1` ＋ Mathlib `d13f23b7…` 与 N=7 参考仓库同钉，
   **一律禁止 `lake update`**。

## 当前状态

- 数值阶段：**完成**（见上表与 `PROGRESS.md` 记录的实跑命令与输出）。
- Lean 阶段：**奠基**。挑战文件已写好（4 个 sorry），可采纳性引理（`gyroSqDip_injective`、
  `gyroSqDip_mem`）按参考仓库模式完整写出；四条挑战定理未证明。
  `ThomsonN10/Solution.lean` 为占位。**注意**：本机环境未能在奠基运行中获取
  Mathlib，`lake build` 未运行过（详见 `PROGRESS.md` 的"Lean 构建实录"），故挑战
  文件尚未经过编译检验。
- 方法蓝本：Kryvonos–Liehr–Taylor 的 N=8 论文（`references/klt-n8-paper.pdf`）、
  Vals AI 的 N=7 仓库（`references/thomson-n7-lean`，四层方法：三点 SDP 主界 → slab
  分裂 → cap 刚性 → 精确二阶局部极小性）。

## 仓库布局

    README.md            本文件
    PROGRESS.md          进展日志（每次运行追加；本次为奠基运行）
    notes/strategy.md    攻坚路线（N=10 的机会与风险）
    numerics/            energy.py / optimize.py / family.py / reference_config.json
    formal/lean/         自包含 Lake 包（仅依赖 Mathlib，rev 与 N=7 参考仓库同钉）
      ComparatorChallenges/ThomsonN10.lean   固定命题（4 个 sorry）
      ThomsonN10.lean / ThomsonN10/Solution.lean   根模块与证明占位
      scripts/           check.sh、DumpBody.lean、compare_statements.py、
                         CheckAxioms.lean、negative-control.sh、pin_hashes.sh
