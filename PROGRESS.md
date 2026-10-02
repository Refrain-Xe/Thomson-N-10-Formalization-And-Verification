# PROGRESS（进展日志）

本文件由各次运行顺序追加。当前条目：**奠基运行，2026-10-02**。

## 本次做了什么（2026-10-02，奠基运行）

1. **读蓝本**：`references/thomson-n7-lean/REPRODUCE.md`（验收脚本蓝本，含工具链与
   Mathlib pins：Lean `v4.34.1`、Mathlib `d13f23b7…`）、`formal/lean/scripts/check.sh`
   （check/negative-control/pin_hashes 六件套的来源）、
   `ComparatorChallenges/ThomsonN7.lean`（挑战文件写法蓝本：`SphereConfig`/`coulombEnergy`
   /`cyl` 定义与 `pentBipyramid`/`triCapPrism` 的可采纳性证明模式）、
   `references/klt-n8-paper.pdf`（33 页，抽取全文通读 §1–§2 的七步证明骨架与 §4/§6/§9
   结构，作为 `notes/strategy.md` 的依据）。
2. **仓库骨架** `thomson-n10/`（git 初始化，工作树干净）：
   - `README.md`（定理陈述、猜测最优构型与参考能量、两阶段验收标准、当前状态）、
     `notes/strategy.md`（攻坚路线：三点 SDP → slab → 管状邻域刚性；含 N=10 特有
     机会与风险）、本文件。
   - `formal/lean/`：自包含 Lake 包，`name = "ThomsonN10"`，仅依赖 Mathlib
     `d13f23b723b8a846827a245b89c10fc7d3f11612`（与参考仓库同 rev）；
     `lean-toolchain`（`leanprover/lean4:v4.34.1`）、`.gitignore`、
     `scripts/DumpBody.lean` 自参考仓库原样拷贝（diff 验证逐字节相同）；
     `lake-manifest.json` 拷贝后**仅**把根包名 `"ThomsonN7"` 改为 `"ThomsonN10"`
     （依赖 pins 逐字节不变，diff 已验证）。未运行 `lake update`。
   - `ComparatorChallenges/ThomsonN10.lean`：固定挑战命题，4 个 `sorry`：
     `thomson_ten_M0`（E ≥ 45/2）、`thomson_ten_M1`（E ≥ 517/16）、`thomson_ten`
     （∃ z ∈ (0,1)，`gyroSqDip z` 全局最小）、`thomson_ten_unique`（最优构型在正交
     变换＋重排下等于某个 `gyroSqDip z`，以"∀ y, E x ≤ E y"为全局最优假设——写法
     同姊妹仓库 thomson-n9 的 `thomson_nine_unique`）。`gyroSqDip`（参数 z）为本仓库
     自行编写：索引 0–3 上方正方形（半径 √(1−z²)、角 π/4 + kπ/2、高 z），4–7 下方
     正方形（角 kπ/2、高 −z），8 北极、9 南极；可采纳性证明
     （`sq_idx_inj/gsd_top/gsd_bot/gsd_north/gsd_south/gsd_cases/gyroSqDip_injective/
     gyroSqDip_mem`）照参考仓库 `pentBipyramid`/`triCapPrism` 的模式（`cyl`、
     `norm_sq_cyl`、`int_eq_zero_of_cos_eq_one`，模数取 4），其依赖的 4 条通用辅助
     引理逐字移植自参考文件并在头注注明出处。
   - `ThomsonN10.lean` 根模块（`import ThomsonN10.Solution`）与
     `ThomsonN10/Solution.lean` 占位（`import Mathlib` ＋ 未来证明结构说明；无
     sorry、无公理、无元编程）。
   - `scripts/`：`check.sh`（适配：包名/定理名/4 个 sorry；`SHA256SUMS.txt` 不存在时
     跳过哈希步；语句比对在解文件尚无任何常量时报 DEFERRED）、`DumpBody.lean`
     （原样）、`compare_statements.py`（SKIP 集合为空）、`CheckAxioms.lean`（奠基期
     检查挑战文件中已证引理的公理）、`negative-control.sh`（篡改 `thomson_ten`
     不等号须被检出；奠基期以未篡改挑战文件的 dump 充当解方 dump）、`pin_hashes.sh`
     （把 git 跟踪文件的 sha256 钉入 `SHA256SUMS.txt`）。
   - `numerics/`：`energy.py`（`coulomb_energy` ＋ `gyro_sq_dip` 的 Python 对应物）、
     `optimize.py`（64 起点 L-BFGS-B＋SLSQP 抛光）、`family.py`（族一维优化＋闭式
     交叉核对＋与全局优化器一致性验证）、`reference_config.json`。
3. **数值复现**（环境：macOS 15.6 arm64，miniconda python3 3.13，numpy 2.4.6，
   scipy 1.17.1）。期间修掉两处实现 bug：optimize.py 抛光阶段曾把能量写成
   Riesz s=3/2（`1/√(d³)`），family.py 闭式漏了"方形-对侧极"8 对（距离 √(2+2z)）；
   均已修正并复跑验证（见下）。

## 验收结果（本次实际运行的命令与输出）

以下命令都在本次运行中实际执行；未运行的一律写在"遗留问题"。

1. `python3 thomson-n10/numerics/optimize.py` → 退出码 0（**验收门**）：
   - `multi-start L-BFGS-B + SLSQP polish: 64 random starts, seed 20261002`；
     64/64 起点收敛到同一极小盆；
   - `best energy  E = 32.716949460147575`，
     `|E - E_ref| = 1.476e-10`（阈值 1e-6），`ACCEPTANCE OK`；
   - 写出 `numerics/reference_config.json`（17 位有效数字），规范定向后构型为
     标准姿态：两极 (0,0,±1)、8 个方形点在 z = ±0.4226874241、r = 0.9062755329、
     上方角 45°+90°k、下方角 90°k（即恰为 `gyroSqDip` 的约定姿态，仅指标排列不同）。
2. `python3 thomson-n10/numerics/family.py` → 退出码 0：
   - `z* = 0.42268742406638066`，`E(z*) = 32.716949460147582`，
     `dE/dz(z*) = 0.000e+00`；
   - 闭式交叉核对 diff `7.11e-15`；与全局优化器能量差 `-7.105e-15`；
     成对距离谱一致到 `3.168e-11`；`FAMILY CHECK OK`。
3. 复跑 `optimize.py` 两次输出一致（`reference_config.json` 逐字节相同）。
4. 脚本静态验证：`bash -n` 对 `check.sh`、`negative-control.sh`、`pin_hashes.sh`
   通过；`python3 -m py_compile` 对 `compare_statements.py` 通过。
5. 挑战文件移植保真：参考文件的两个区段（定义 `R3..cyl` 14 行、辅助引理
   `norm_sq_cyl_sub..cos_sub_eq_one_of_cyl_eq` 32 行）在本仓库挑战文件中逐字节出现，
   `ALL PORTED REGIONS VERBATIM: True`（脚本实测）。
6. **Lean 构建：未运行**（原因与细节见下节"Lean 构建实录"）。

## Lean 构建实录

**本次未运行 `lake build`，一行 Lean 都没有编译过；挑战文件能否构建未经检验。**
过程与原因：本机此前无 Lean 工具链（`elan` 已装但 `elan toolchain list` 显示
`no installed toolchains`）。本次先安装了钉死的 `leanprover/lean4:v4.34.1`
（`elan toolchain install leanprover/lean4:v4.34.1`，退出码 0，下载约 25 分钟、
约 150 KB/s；装后 `lean` 可运行，`#eval 1+1` 输出 `2`）。但 `lake build` 还需要
Mathlib：本机无任何 Mathlib 缓存（`~/.cache/mathlib` 不存在，各仓库 `.lake/` 均无），
实测 github.com 的 release 大文件下载几乎不可用（对 lean-4.34.1 release 资产
测速为 `1124 B/s`），`lake exe cache get`（约 5 GB）与 Mathlib 源码克隆编译（数小时＋
14 GB 内存）在本环境不可行。Lean 侧本次只完成了静态验证（`bash -n`／`py_compile`／
移植区段逐字节核对）。工具链现已装好，下一运行若网络允许可直接 `lake exe cache get`。

## 遗留问题（后续运行接着做）

1. **`lake build ThomsonN10 ComparatorChallenges` 未运行**（原因见上节；工具链
   v4.34.1 本次已装好，卡在 Mathlib 获取）。构建必须达到：挑战文件恰好 4 个
   `declaration uses sorry` 警告、移植引理 0 错误。若个别 `simp`/`omega` 调用在
   v4.34.1＋钉死的 Mathlib rev 下失败，允许且仅允许对 `gyroSqDip` 的可采纳性引理做
   战术级修补（命题陈述不许动）。
2. `scripts/check.sh` 全链路（含 `CheckAxioms.lean` 公理打印、语句比对 DEFERRED 分支、
   `negative-control.sh` 负控制）未在真 Lean 环境运行。
3. `SHA256SUMS.txt` 未钉（按设计：待挑战文件在真环境构建通过后再
   `bash scripts/pin_hashes.sh` 冻结）。
4. Lean Comparator / 第二内核（nanoda）未配置（参考仓库 REPRODUCE.md 的进阶层，
   需 cargo；待有 Solution 后再加）。
5. 数值侧待办：Gegenbauer/Yudin LP 界在 N=10 的紧度扫描（本次已测：线性切线界
   ≈ 30.19、二次矩界 ≈ 31.91，均低于 M1 的 32.3125，说明 M1 需要更强机制）；
   `z*` 的最小多项式；次低极小与鞍点间隙测量（见 `notes/strategy.md` §5）。
6. 四条挑战定理均未证明（挑战文件 4 个 `sorry`，即项目本体）。

## 复审修复（2026-10-02，同日第二次 commit）

复审指出（severity: medium）：`scripts/check.sh` 的 token 扫描（原 43–46 行）与
sorry 计数（原 54–57 行）**只打印不强制**——若 Solution.lean 含 `sorry`/
`native_decide`，或挑战文件 sorry 警告数偏离 4，脚本仍会打印 DONE（缺陷继承自参考
仓库 check.sh 的同款写法）。修复：

1. **step 2 强制化**：token 扫描命中即打印命中行并 `exit 1`
   （`FORBIDDEN TOKEN in $SOL: the token scan must be empty`）。
2. **step 4 强制化**：挑战文件 sorry 警告数 ≠ 4 → `exit 1`（`SORRY COUNT
   MISMATCH`）；Solution.lean 出现任何 sorry 警告 → `exit 1`（`FORBIDDEN`）。
3. 相应地，`ThomsonN10/Solution.lean` 占位文件的说明段原来含字面 `sorry`/
   `native_decide` 字样（会被原始文本扫描误命中），已改写为不含禁 token 的等价
   表述（"unproved declarations, compiler-trust escapes, extra postulates, hidden
   values and metaprogramming"）。其余步骤本就有强制（step 5 公理 grep＋exit 1，
   step 6 的 `compare_statements.py` 经 `set -euo pipefail` 传导退出码）。

**修复后的实测**（全部本次实跑；完整 `check.sh` 仍因无 Mathlib 未跑，见上文）：

- `bash -n scripts/check.sh` 通过。
- `SKIP_BUILD=1 bash scripts/check.sh`（真仓库）→ 退出码 0，token 扫描输出
  `token scan clean: no forbidden tokens in ThomsonN10/Solution.lean`。
- 负测试 A（临时目录拷贝，向 Solution.lean 追加 `theorem hole : True := by sorry`）：
  `SKIP_BUILD=1` → 退出码 1，`FORBIDDEN TOKEN in ThomsonN10/Solution.lean`。
- 负测试 B（追加 `axiom bogus : False`）：同上，退出码 1。
- step 4 计数强制逻辑：用脚本中的 7 行原样片段对合成 build.log 实测——
  4 条挑战 sorry 警告＋0 条解方 → 退出码 0；3 条挑战 → `SORRY COUNT MISMATCH`，
  退出码 1；解方 1 条 → `FORBIDDEN`，退出码 1。

未动之处：step 3 的 `lake exe cache get || echo …` 保持非致命（沿用参考仓库设计：
缓存失败则从源码编译，构建本身仍会强制）。
