import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

universe u v

abbrev vomEndeMatrixMap (n : Type u) :=
  Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ

/-- Choi matrix with the input index first, as in the paper. -/
noncomputable def vomEndeChoi {n : Type u} [Fintype n] [DecidableEq n] (Φ : vomEndeMatrixMap n) :
    Matrix (n × n) (n × n) ℂ :=
  fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Complete positivity via Choi's theorem in finite dimension. -/
def vomEndeCP {n : Type u} [Fintype n] [DecidableEq n] (Φ : vomEndeMatrixMap n) : Prop :=
  (vomEndeChoi Φ).PosSemidef

def vomEndeCPTP {n : Type u} [Fintype n] [DecidableEq n] (Φ : vomEndeMatrixMap n) : Prop :=
  vomEndeCP Φ ∧ ∀ X, Matrix.trace (Φ X) = Matrix.trace X

def vomEndeKrausRepresentation {n : Type u} [Fintype n]
    {ι : Type v} [Fintype ι] (K : ι → Matrix n n ℂ) (Φ : vomEndeMatrixMap n) : Prop :=
  ∀ X, (∑ j, K j * X * (K j)ᴴ) = Φ X

def vomEndeOrthogonalUnitPair {n : Type u} [Fintype n] (x y : n → ℂ) : Prop :=
  star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧ star x ⬝ᵥ y = 0

noncomputable def vomEndeKetbra {n : Type u} (x y : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec x (star y)

/-- The inverse of the elementary channel for an orthogonal pair, equation (2). -/
noncomputable def vomEndeElementaryInverse {n : Type u} [Fintype n] [DecidableEq n]
    (t : ℝ) (x y : n → ℂ) : vomEndeMatrixMap n :=
  let R : Matrix n n ℂ :=
    1 + ((Real.sqrt (1 - t) : ℂ)⁻¹ - 1) • vomEndeKetbra x x
  let T := vomEndeKetbra y x
  LinearMap.mulLeftRight ℂ (R, Rᴴ) -
    ((t / (1 - t) : ℝ) : ℂ) • LinearMap.mulLeftRight ℂ (T, Tᴴ)

def vomEndeDivides {n : Type u} [Fintype n] [DecidableEq n]
    (Φ : vomEndeMatrixMap n) (x y : n → ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ vomEndeCP (Φ.comp (vomEndeElementaryInverse t x y))

def vomEndeNecessary {n : Type u} [Fintype n] {ι : Type v} [Fintype ι]
    (K : ι → Matrix n n ℂ) (x y : n → ℂ) : Prop :=
  ∀ G : Matrix n n ℂ,
    (∀ H ∈ Submodule.span ℂ (Set.range K), Matrix.trace (Hᴴ * G) = 0) →
      ∀ j, star y ⬝ᵥ (((K j)ᴴ * G) *ᵥ x) = 0

def vomEndeSufficient {n : Type u} [Fintype n] {ι : Type v} [Fintype ι]
    (K : ι → Matrix n n ℂ) (x y : n → ℂ) : Prop :=
  vomEndeNecessary K x y ∧
    ∀ G : Matrix n n ℂ,
      (∀ H ∈ Submodule.span ℂ (Set.range K), Matrix.trace (Hᴴ * G) = 0) →
        ∀ j, star x ⬝ᵥ (((K j)ᴴ * G) *ᵥ x) = 0

def wishpool_target_prop : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n], 2 ≤ Fintype.card n →
    (∀ (ι : Type v) [Fintype ι] (K : ι → Matrix n n ℂ)
      (Φ : vomEndeMatrixMap n), vomEndeCPTP Φ → vomEndeKrausRepresentation K Φ →
        ∀ x y : n → ℂ, vomEndeOrthogonalUnitPair x y →
          (vomEndeNecessary K x y ↔ vomEndeDivides Φ x y)) ∧
    (∀ (ι : Type v) [Fintype ι] (K : ι → Matrix n n ℂ)
      (Φ : vomEndeMatrixMap n), vomEndeCPTP Φ → vomEndeKrausRepresentation K Φ →
        ((∃ x y : n → ℂ, vomEndeOrthogonalUnitPair x y ∧ vomEndeNecessary K x y) ↔
          ∃ x y : n → ℂ, vomEndeOrthogonalUnitPair x y ∧ vomEndeDivides Φ x y)) ∧
    (∃ Φ : vomEndeMatrixMap n, vomEndeCPTP Φ ∧
      (∃ x y : n → ℂ, vomEndeOrthogonalUnitPair x y ∧ vomEndeDivides Φ x y) ∧
      ∀ (ι : Type v) [Fintype ι] (K : ι → Matrix n n ℂ),
        vomEndeKrausRepresentation K Φ →
          ∀ x y : n → ℂ, vomEndeOrthogonalUnitPair x y → ¬ vomEndeSufficient K x y)
