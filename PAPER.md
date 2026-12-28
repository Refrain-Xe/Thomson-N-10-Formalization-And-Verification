# The Gyroelongated Square Bipyramid Is the Unique Minimizer of the Coulomb Energy of Ten Points on the Sphere

**Authors:** Li, Yang

**Published:** 2026-11-24

**DOI:** [10.5281/zenodo.24485598](https://doi.org/10.5281/zenodo.24485598)

**Zenodo record:** https://zenodo.org/records/24485598

## Abstract

We prove that among all configurations of ten distinct points on the unit sphere $S^2 \subset \mathbb{R}^3$, the Coulomb energy $E(x) = \sum_{1 \le i < j \le 10} \|x_i - x_j\|^{-1}$ is globally minimized by the $D_{4d}$ gyroelongated square bipyramid $X_{\mathrm{GSD}}(z^*)$ with $z^* \approx 0.42268742404398606617$ and $E(X_{\mathrm{GSD}}(z^*)) \approx 32.71694946014758815456$, and that every minimizer is equivalent to $X_{\mathrm{GSD}}(z^*)$ up to $O(3) \times S_{10}$.

Our computer-assisted proof needs no typed $(2,8)$-slab split. Two untyped $S_3$-equivariant three-point SDP certificates with uncapped harmonics $K = M$ suffice: (1) a single global degree-18 certificate ($M=K=10$) on $[-1,1]$ gives a certified lower bound within $1.834 \times 10^{-18}$ of $E(X_{\mathrm{GSD}}(z^*))$ ($8.59 \times 10^{-19}$ in exact rational arithmetic) and, paired with a 7-piece degree-37 Bernstein certificate, forces every inner product into seven tubes around the spectrum of $X_{\mathrm{GSD}}(z^*)$ (within $10^{-7}$ of $-1$ and $5 \times 10^{-5}$ of the six interior levels); (2) a degree-10 certificate ($M=K=6$) on $[-4/5,1]$ excludes configurations without a near-antipodal pair by margin $> 9.02 \times 10^{-3}$. Five scale-$10^8$ interval Gram determinant lemmas ($\det_3 \ge 0$, $\det_4 = 0$) prove combinatorial rigidity with zero backtracking search, explicit Gram-Schmidt alignment enters a Frobenius ball of radius $1/500$ with zero SVD machinery, and compact $O(3)$ gauge fixing, Bregman-Young bounds, and a $30 \times 30$ integer-Cholesky Hessian prove strict local minimality with coercivity constant $1/200$.

Every step is verified in the Lean 4 kernel over Mathlib (Lean v4.34.1) via binary bit-tries and 19 parallel 2D-Kronecker slices across 35 modules (12,088 lines), with zero sorrys, no native_decide, and only Lean's standard axioms (propext, Classical.choice, Quot.sound).

## Paper

- [thomson-n10-paper.pdf](https://zenodo.org/records/24485598/files/thomson-n10-paper.pdf?download=1)

## Citation

```bibtex
@misc{li2026_24485598,
  author = {Li, Yang},
  title = {The Gyroelongated Square Bipyramid Is the Unique Minimizer of the Coulomb Energy of Ten Points on the Sphere},
  year = {2026},
  publisher = {Zenodo},
  doi = {10.5281/zenodo.24485598},
  url = {https://doi.org/10.5281/zenodo.24485598}
}
```
