import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

abbrev Pt316 (d : ℕ) := Fin d → ℝ

noncomputable def dim316 {d : ℕ} (S : Finset (Pt316 d)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (S : Set (Pt316 d)))

def supporting316 {d : ℕ} (S T : Finset (Pt316 d)) : Prop :=
  T.Nonempty ∧ ∃ L : Pt316 d →ₗ[ℝ] ℝ, ∃ a : ℝ,
    (∀ x ∈ S, L x ≤ a) ∧ ∀ x ∈ S, (x ∈ T ↔ L x = a)

noncomputable def faces316 {d : ℕ} (S : Finset (Pt316 d)) (k : ℕ) :
    Finset (Finset (Pt316 d)) := by
  classical
  exact S.powerset.filter fun T => supporting316 S T ∧ dim316 T = k

noncomputable def f316 {d : ℕ} (S : Finset (Pt316 d)) (k : ℕ) : ℕ :=
  (faces316 S k).card

def vectors316 : Set (Fin 4 → ℝ) :=
  {v | ∃ S : Finset (Pt316 4), dim316 S = 4 ∧ ∀ i : Fin 4, v i = (f316 S i.val : ℝ)}

def wishpool_target_prop : Prop :=
  ∃ z : Fin 4 → ℤ, (fun i => (z i : ℝ)) ∈ convexHull ℝ vectors316 ∧
    (fun i => (z i : ℝ)) ∉ vectors316