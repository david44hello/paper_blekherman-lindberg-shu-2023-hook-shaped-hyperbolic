/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions for Hook-Shaped Symmetric Hyperbolic Polynomials

Pure-Mathlib definitions of univariate real-rootedness, the degree-`m` and `0`-sum polynomial
subspaces `ℝ[t]_m` and `ℝ[t]_{m,0}`, diagonal `0`-sum linear maps, the reference polynomials
`g_0^+` and `g_0^-`, normalized coefficients, the canonical bilinear operator `T_g`, polar
derivative `D_m`, coefficient reversal `R_m`, degree-`m` Schur–Szegő composition `⋆_m`,
normalized elementary symmetric polynomials `ẽ_k^n`, hook-shaped symmetric polynomials `Γ_{n,d}`,
hyperbolicity with respect to a direction, directional and mixed derivatives `D_1` and `Δ_{1,1}`,
the interior root cone `int(H_{+,0,d})`, symmetric Bézoutian matrices, and the explicit
non-extendable and sum-of-squares counterexample families.
-/

@[expose] public section

namespace BLS082

/-- A real univariate polynomial is real-rooted if it splits completely over `ℝ`
(this includes the zero polynomial and lower-degree real-rooted polynomials). -/
def IsRealRooted (p : Polynomial ℝ) : Prop :=
  p.Splits

/-- The space `ℝ[t]_m` of real univariate polynomials of degree at most `m`. -/
noncomputable def polyLe (m : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLT ℝ (m + 1)

/-- The hyperplane `ℝ[t]_{m,0} := {f ∈ ℝ[t]_m : [t^{m-1}] f = 0}` of `0`-sum polynomials
(for `m ≥ 1`). -/
noncomputable def polyZeroSum (m : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLT ℝ (m + 1) ⊓ LinearMap.ker (Polynomial.lcoeff ℝ (m - 1))

/-- A map `T` is a `0`-sum hyperbolicity preserver from `ℝ[t]_{n,0}` to `ℝ[t]_{d,0}` if it
maps every real-rooted polynomial in `ℝ[t]_{n,0}` to a real-rooted polynomial in `ℝ[t]_{d,0}`. -/
def IsZeroSumPreserver (n d : ℕ) (T : Polynomial ℝ → Polynomial ℝ) : Prop :=
  ∀ f ∈ polyZeroSum n, IsRealRooted f → T f ∈ polyZeroSum d ∧ IsRealRooted (T f)

/-- The diagonal linear operator `T : ℝ[t]_{n,0} → ℝ[t]_{d,0}` with multiplier sequence `γ`:
`T(t^{n-k}) = γ_k t^{d-k}` for `k ∈ {0, 2, ..., d}` and `0` for `k = 1` or `k > d`. -/
noncomputable def diagOp (n d : ℕ) (γ : ℕ → ℝ) (f : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if k = 1 then 0 else Polynomial.C (γ k * f.coeff (n - k)) * Polynomial.X ^ (d - k)

/-- The positive reference polynomial `g_0^+(t) := (t - (n - 1))(t + 1)^{n-1} ∈ H_{n,0}`. -/
noncomputable def g0Plus (n : ℕ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C ((n : ℝ) - 1)) * (Polynomial.X + 1) ^ (n - 1)

/-- The negative reference polynomial `g_0^-(t) := (t + (n - 1))(t - 1)^{n-1} ∈ H_{n,0}`. -/
noncomputable def g0Minus (n : ℕ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C ((n : ℝ) - 1)) * (Polynomial.X - 1) ^ (n - 1)

/-- Normalized degree-`d` coefficient `ã_k := C(d, k)^{-1} [t^{d-k}] g`. -/
noncomputable def normCoeff (d : ℕ) (g : Polynomial ℝ) (k : ℕ) : ℝ :=
  g.coeff (d - k) / (Nat.choose d k : ℝ)

/-- The canonical diagonal operator `T_g : ℝ[t]_{n,0} → ℝ[t]_{d,0}` sending `g_0^+` to `g`:
`T_g(h)(t) = ∑_{0 ≤ k ≤ d, k ≠ 1} C(d, k) (ã_k b̃_k / (1 - k)) t^{d-k}`. -/
noncomputable def TgOp (n d : ℕ) (g h : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if k = 1 then 0
    else Polynomial.C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff n h k /
      (1 - (k : ℝ))) * Polynomial.X ^ (d - k)

/-- The degree-`m` coefficient-reversal polynomial `R_m(f)(u) := u^m f(1/u)`. -/
noncomputable def coeffRev (m : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (f.coeff (m - k)) * Polynomial.X ^ k

/-- The polar derivative at `0`: `D_m(f)(t) := m f(t) - t f'(t)`. -/
noncomputable def polarDeriv (m : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (m : ℝ) * f - Polynomial.X * f.derivative

/-- The degree-`m` Schur–Szegő composition `(f ⋆_m h)(t) = ∑_{k=0}^m C(m, k) α_k β_k t^{m-k}`. -/
noncomputable def szegoComp (m : ℕ) (f h : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((Nat.choose m k : ℝ) * normCoeff m f k * normCoeff m h k) *
      Polynomial.X ^ (m - k)

/-- The `k`-th normalized elementary symmetric polynomial `ẽ_k^n(x) := C(n, k)^{-1} e_k(x)`. -/
noncomputable def eTilde (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((Nat.choose n k : ℝ)⁻¹) * MvPolynomial.esymm (Fin n) ℝ k

/-- Hook-shaped symmetric polynomial `∑_{i=1}^{min(n,d)} a_i (ẽ_1^n)^{d-i} ẽ_i^n ∈ Γ_{n,d}`. -/
noncomputable def hookPoly (n d : ℕ) (a : ℕ → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ Finset.Icc 1 (min n d),
    MvPolynomial.C (a i) * (eTilde n 1) ^ (d - i) * eTilde n i

/-- Membership in the hook-shaped subspace `Γ_{n,d} ⊂ ℝ[x_1, ..., x_n]_d`. -/
def IsHookShaped (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ a : ℕ → ℝ, p = hookPoly n d a

/-- Explicit hook-shaped basis coefficients of `p_g` obtained by binomial inversion from `T_g`. -/
noncomputable def hookPolyPgCoeff (d : ℕ) (g : Polynomial ℝ) (i : ℕ) : ℝ :=
  if i = 1 then
    normCoeff d g 0 -
      ∑ l ∈ Finset.Icc 2 d,
        ∑ j ∈ Finset.Icc l d,
          (-1 : ℝ) ^ (j - l) * (Nat.choose j l : ℝ) *
            ((Nat.choose d j : ℝ) * normCoeff d g j / (1 - (j : ℝ)))
  else if 2 ≤ i ∧ i ≤ d then
    ∑ j ∈ Finset.Icc i d,
      (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) *
        ((Nat.choose d j : ℝ) * normCoeff d g j / (1 - (j : ℝ)))
  else 0

/-- The unique hook-shaped symmetric polynomial `p_g ∈ Γ_{n,d}` corresponding to `T_g`
(satisfying `p_g(1) = g.coeff d` and `T_g(h_x)(t) = (-1)^d p_g(x - t 1)` on `{∑ x_j = 0}`). -/
noncomputable def hookPolyPg (n d : ℕ) (g : Polynomial ℝ) : MvPolynomial (Fin n) ℝ :=
  hookPoly n d (hookPolyPgCoeff d g)

/-- The univariate slice polynomial `t ↦ p(x + t v)`. -/
noncomputable def slicePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p

/-- A polynomial `p ∈ ℝ[x_1, ..., x_n]` is hyperbolic with respect to `v ∈ ℝ^n` if `p(v) ≠ 0`
and `t ↦ p(x + t v)` is real-rooted for every `x ∈ ℝ^n`. -/
def IsHyperbolic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  MvPolynomial.eval v p ≠ 0 ∧ ∀ x : Fin n → ℝ, IsRealRooted (slicePoly p x v)

/-- The directional derivative `D_1 p := ∑_i ∂p / ∂x_i` along the all-ones vector `1`. -/
noncomputable def dirDerivOne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i p

/-- The mixed directional derivative `Δ_{1,1} p := (D_1 p)^2 - p D_1^2 p`. -/
noncomputable def mixedDerivOne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  (dirDerivOne p) ^ 2 - p * dirDerivOne (dirDerivOne p)

/-- The monic characteristic polynomial `h_x(t) := ∏_{j=1}^d (t - x_j)`. -/
noncomputable def rootPoly {d : ℕ} (x : Fin d → ℝ) : Polynomial ℝ :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (x j))

/-- Full-degree root condition: `g` has exact degree `d`, is real-rooted, and has at least
`d - 1` roots (counted with multiplicity) lying on one closed half-line (`≥ 0` or `≤ 0`). -/
def HasOneSideAtLeastSubOne (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g.natDegree = d ∧ IsRealRooted g ∧
    (d - 1 ≤ (g.roots.filter (fun r => 0 ≤ r)).card ∨
     d - 1 ≤ (g.roots.filter (fun r => r ≤ 0)).card)

/-- Degree-losing root condition: all finite roots of `g` are real and lie on one closed
half-line (`≥ 0` or `≤ 0`, counting `0` on either half-line and including `g = 0`). -/
def HasAllFiniteRootsOneSide (g : Polynomial ℝ) : Prop :=
  IsRealRooted g ∧ ((∀ r ∈ g.roots, 0 ≤ r) ∨ (∀ r ∈ g.roots, r ≤ 0))

/-- Membership in the closed normalized root cone `H_{+,0,d}` of monic degree-`d` polynomials
with `d - 1` nonnegative roots `r_1, ..., r_{d-1} ≥ 0` and one root `-∑ r_i ≤ 0`. -/
def InHPlus (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g ∈ polyZeroSum d ∧ g.Monic ∧ g.natDegree = d ∧
    ∃ r : Fin (d - 1) → ℝ, (∀ i, 0 ≤ r i) ∧
      g = (Polynomial.X + Polynomial.C (∑ i, r i)) *
        ∏ i, (Polynomial.X - Polynomial.C (r i))

/-- Membership in the open interior root cone `int(H_{+,0,d})` with strictly distinct positive
roots `r_1 > ... > r_{d-1} > 0` and negative root `-∑ r_i < 0`. -/
def InIntHPlus (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g ∈ polyZeroSum d ∧ g.Monic ∧ g.natDegree = d ∧
    ∃ r : Fin (d - 1) → ℝ, StrictAnti r ∧ (∀ i, 0 < r i) ∧
      g = (Polynomial.X + Polynomial.C (∑ i, r i)) *
        ∏ i, (Polynomial.X - Polynomial.C (r i))

/-- The symmetric `m × m` Bézoutian matrix of `B(A, B)(s, t) := (A(s) B(t) - A(t) B(s))/(s - t)`
in the monomial basis `1, s, ..., s^{m-1}`. -/
noncomputable def bezoutianMatrix (m : ℕ) (A B : Polynomial ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j =>
    ∑ k ∈ Finset.range (min i.val j.val + 1),
      (A.coeff (i.val + j.val + 1 - k) * B.coeff k -
       A.coeff k * B.coeff (i.val + j.val + 1 - k)))

/-- The non-extendable symbol `g_d(t) := t^{d-5}(t + 6)(t - 1)^2(t - 2)^2` for `d ≥ 5`. -/
noncomputable def gNonExt (d : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ (d - 5) * (Polynomial.X + 6) * (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) ^ 2

/-- The explicit counterexample hook-shaped polynomial `p_{n,d}(x) := 2 (ẽ_1^n)^d - (ẽ_1^n)^{d-2} ẽ_2^n`. -/
noncomputable def pConj22 (n d : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (2 : ℝ) * (eTilde n 1) ^ d - (eTilde n 1) ^ (d - 2) * eTilde n 2

/-- `F ∈ ℝ[x_1, ..., x_n]` is an explicit rational sum of squares: a finite nonnegative
`ℚ`-linear combination of squares of rational polynomials. -/
def IsRationalSOS {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℚ) (q : Fin k → MvPolynomial (Fin n) ℚ),
    (∀ j, 0 ≤ c j) ∧
    F = ∑ j : Fin k, MvPolynomial.C (c j : ℝ) * (MvPolynomial.map (Rat.castHom ℝ) (q j)) ^ 2

end BLS082

end
