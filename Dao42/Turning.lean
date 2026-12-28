module

public import Dao42.FurtherAxes
public import Dao42.UseCases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The twin, with a third axis

`Dao42.UseCases` shows that the numbers on two axes have exactly one nontrivial symmetry, the twin
`i ↔ -i` (`id_or_conj`), and `Dao42.Supplement` that one axis has none (`no_twin_on_the_line`).
The identity and the twin are two separate maps. Nothing lies between them.

With the third unit `j` posited this changes. Turning about the `j` axis is a symmetry for every
angle, and the family is continuous. At angle `0` it is the identity. At angle `π` it sends `i` to
`-i`. So on three axes `i` is turned into its twin along a path of symmetries.

* `turn_respects`: every turn respects the four steps.
* `turn_zero`, `turn_pi_qi`: the two ends of the path.
* `turn_pi_plane`: on the plane of `1` and `i` the turn by `π` is exactly the twin,
  `a + b i ↦ a - b i`.
* `continuous_turn`: the path is continuous in the angle.
* `twin_by_turning`: the statements above, as one proposition.
* `star_not_respects_ratio`: quaternion conjugation, the naive generalization of the twin, does
  not respect ratio. On three axes the twin generalizes as a turn.
-/

@[expose] public section

open Filter Topology
open scoped Quaternion

namespace Dao42

/-- The quaternion `cos (θ/2) + sin (θ/2) j`. Conjugating by it turns by `θ` about the `j` axis. -/
noncomputable def turner (θ : ℝ) : ℍ[ℝ] :=
  (Real.cos (θ / 2) : ℍ[ℝ]) + (Real.sin (θ / 2) : ℍ[ℝ]) * qj

/-- The turn by `θ` about the `j` axis. -/
noncomputable def turn (θ : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] := turner θ * x * (turner θ)⁻¹

theorem turner_re (θ : ℝ) : (turner θ).re = Real.cos (θ / 2) := by simp [turner, qj]

theorem turner_imJ (θ : ℝ) : (turner θ).imJ = Real.sin (θ / 2) := by simp [turner, qj]

theorem turner_ne_zero (θ : ℝ) : turner θ ≠ 0 := fun h => by
  have h1 : Real.cos (θ / 2) = 0 := by rw [← turner_re, h]; rfl
  have h2 : Real.sin (θ / 2) = 0 := by rw [← turner_imJ, h]; rfl
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [h1, h2] at h3
  norm_num at h3

theorem turn_sub (θ : ℝ) (x y : ℍ[ℝ]) : turn θ (x - y) = turn θ x - turn θ y := by
  simp only [turn, mul_sub, sub_mul]

theorem turn_div (θ : ℝ) (x y : ℍ[ℝ]) : turn θ (x / y) = turn θ x / turn θ y := by
  have hu := turner_ne_zero θ
  simp only [turn, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc]
  rw [inv_mul_cancel_left₀ hu]

theorem turn_one (θ : ℝ) : turn θ 1 = 1 := by
  simp [turn, turner_ne_zero θ]

theorem continuous_turn_apply (θ : ℝ) : Continuous (turn θ) :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- Every turn respects the four steps. -/
theorem turn_respects (U V : Set ℍ[ℝ]) (θ : ℝ) : Respects (modelH U) (modelH V) (turn θ) :=
  ⟨turn_sub θ, turn_div θ, fun _ x h => ((continuous_turn_apply θ).tendsto x).comp h⟩

theorem continuous_turner : Continuous turner := by
  have hc : Continuous fun θ : ℝ => ((Real.cos (θ / 2) : ℝ) : ℍ[ℝ]) :=
    Quaternion.continuous_coe.comp (Real.continuous_cos.comp (continuous_id.div_const 2))
  have hs : Continuous fun θ : ℝ => ((Real.sin (θ / 2) : ℝ) : ℍ[ℝ]) :=
    Quaternion.continuous_coe.comp (Real.continuous_sin.comp (continuous_id.div_const 2))
  exact hc.add (hs.mul continuous_const)

/-- The path is continuous in the angle. -/
theorem continuous_turn (x : ℍ[ℝ]) : Continuous fun θ => turn θ x :=
  (continuous_turner.mul continuous_const).mul (continuous_turner.inv₀ turner_ne_zero)

theorem turner_zero : turner 0 = 1 := by
  simp [turner]

/-- At angle `0` the turn is the identity. -/
theorem turn_zero : turn 0 = id := by
  funext x
  simp [turn, turner_zero]

theorem turner_pi : turner Real.pi = qj := by
  simp [turner]

theorem qj_inv : qj⁻¹ = -qj := by
  ext <;> simp [qj, Quaternion.inv_def, Quaternion.normSq_def']

/-- At angle `π` the turn sends `i` to `-i`. -/
theorem turn_pi_qi : turn Real.pi qi = -qi := by
  rw [turn, turner_pi, qj_inv]
  ext <;> simp [qi, qj]

/-- On the plane of `1` and `i` the turn by `π` is the twin: it sends `a + b i` to `a - b i`. -/
theorem turn_pi_plane (a b : ℝ) :
    turn Real.pi ((a : ℍ[ℝ]) + (b : ℍ[ℝ]) * qi) = (a : ℍ[ℝ]) - (b : ℍ[ℝ]) * qi := by
  rw [turn, turner_pi, qj_inv]
  ext <;> simp [qi, qj]

/-- **The twin by turning.** With the third axis posited there is a continuous family of
symmetries of the four steps, fixing `1`, that starts at the identity and ends at a map sending
`i` to `-i`. -/
theorem twin_by_turning :
    (∀ θ, Respects (modelH {1, qi, qj}) (modelH {1, qi, qj}) (turn θ)) ∧ (∀ θ, turn θ 1 = 1) ∧
      (∀ x, Continuous fun θ => turn θ x) ∧ turn 0 = id ∧ turn Real.pi qi = -qi :=
  ⟨turn_respects _ _, turn_one, continuous_turn, turn_zero, turn_pi_qi⟩

/-- Quaternion conjugation does not respect ratio: it is not a symmetry of the four steps. -/
theorem star_not_respects_ratio : star (qi / qj) ≠ star qi / star qj := fun h => by
  have := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp [qi, qj, div_eq_mul_inv, Quaternion.inv_def, Quaternion.normSq_def'] at this
  norm_num at this

end Dao42
