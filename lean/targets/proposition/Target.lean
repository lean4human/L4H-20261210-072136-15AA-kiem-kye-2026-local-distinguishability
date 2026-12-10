import Mathlib

open Matrix Topology

abbrev KiemKyeMatrix (m n : ℕ) := Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ

/-- Schmidt rank in the product basis. -/
noncomputable def KiemKyeTarget.schmidtRank {m n : ℕ} (x : Fin m × Fin n → ℂ) : ℕ :=
  (Matrix.of fun i j => x (i, j)).rank

/-- The affine space of trace-one Hermitian matrices. -/
def KiemKyeTarget.ambient (m n : ℕ) : Set (KiemKyeMatrix m n) :=
  {W | W.IsHermitian ∧ W.trace = 1}

/-- The blockpositive set in the trace-one affine space. -/
def KiemKyeTarget.BP (m n k : ℕ) : Set (KiemKyeMatrix m n) :=
  {W | W ∈ KiemKyeTarget.ambient m n ∧
    ∀ x : Fin m × Fin n → ℂ,
      KiemKyeTarget.schmidtRank x ≤ k → 0 ≤ (star x ⬝ᵥ (W *ᵥ x)).re}

/-- The normalized orthogonal projection onto the complement of E. -/
noncomputable def KiemKyeTarget.rhoPerp {m n : ℕ}
    (E : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin n))) : KiemKyeMatrix m n :=
  ((Module.finrank ℂ Eᗮ : ℂ)⁻¹) • Matrix.toEuclideanLin.symm Eᗮ.starProjection.toLinearMap

/-- Boundary taken relative to the trace-one affine space. -/
def KiemKyeTarget.OnBoundary (m n k : ℕ) (ρ : KiemKyeMatrix m n) : Prop :=
  ρ ∈ KiemKyeTarget.BP m n k ∧
    ρ ∈ closure (KiemKyeTarget.ambient m n \ KiemKyeTarget.BP m n k)

/-- Every neighbourhood meets the difference of the two sets. -/
def KiemKyeTarget.LocallyDistinguishable {m n : ℕ}
    (C D : Set (KiemKyeMatrix m n)) (ρ : KiemKyeMatrix m n) : Prop :=
  ∀ N ∈ 𝓝 ρ, (N ∩ (C \ D)).Nonempty

/-- Kiem and Kye's conjecture on boundary projection states. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ) (E : Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin n))), E ≠ ⊥ → E ≠ ⊤ →
    ∀ k ℓ : ℕ, 1 ≤ k → k ≤ ℓ → ℓ < min m n →
      KiemKyeTarget.OnBoundary m n k (KiemKyeTarget.rhoPerp E) →
      KiemKyeTarget.LocallyDistinguishable
        (KiemKyeTarget.BP m n ℓ) (KiemKyeTarget.BP m n (ℓ + 1)) (KiemKyeTarget.rhoPerp E)
