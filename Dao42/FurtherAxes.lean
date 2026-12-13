module

public import Dao42.Basic
public import Mathlib.Analysis.Quaternion

/-!
# Further axes

The posit can be repeated. `Dao42.Basic` posits `1` and `i` and obtains `ℂ`. Here a third unit
`j` is posited, and the same four operations (positing, difference, ratio, limit) produce every
quaternion.

* `three_axes`: from the units `1`, `i`, `j`, every quaternion is produced.
* `j_not_from_one_i`: `j` is a new axis. It is not produced from `1` and `i`.
* `price_of_the_third_axis`: the new axis costs commutativity.
-/

@[expose] public section

open Filter Topology
open scoped Quaternion

namespace Dao42

/-- The four operations on the quaternions, with posited units `U`. -/
noncomputable def modelH (U : Set ℍ[ℝ]) : Steps ℍ[ℝ] where
  posit := U
  differ x y := x - y
  couple x y := x / y
  cast u x := Tendsto u atTop (𝓝 x)

/-- The unit `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The unit `j`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

namespace ModelH

variable {U : Set ℍ[ℝ]}

theorem sub {x y : ℍ[ℝ]} (hx : Produced (modelH U) x) (hy : Produced (modelH U) y) :
    Produced (modelH U) (x - y) := Produced.differ hx hy

theorem div {x y : ℍ[ℝ]} (hx : Produced (modelH U) x) (hy : Produced (modelH U) y) :
    Produced (modelH U) (x / y) := Produced.couple hx hy

theorem lim {u : ℕ → ℍ[ℝ]} {x : ℍ[ℝ]} (hu : ∀ n, Produced (modelH U) (u n))
    (h : Tendsto u atTop (𝓝 x)) : Produced (modelH U) x := Produced.cast hu h

/-- If no posited unit has a `j` or `k` component, nothing produced has one. -/
theorem imJ_imK_eq_zero (hU : ∀ x ∈ U, x.imJ = 0 ∧ x.imK = 0) {q : ℍ[ℝ]}
    (h : Produced (modelH U) q) : q.imJ = 0 ∧ q.imK = 0 :=
  Produced.mem (S := modelH U) (C := {q | q.imJ = 0 ∧ q.imK = 0}) hU
    (by
      rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
      exact ⟨by show (x - y).imJ = 0; simp [h1, h3], by show (x - y).imK = 0; simp [h2, h4]⟩)
    (by
      rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
      exact ⟨by show (x / y).imJ = 0; simp [div_eq_mul_inv, Quaternion.inv_def, h1, h2, h3, h4],
        by show (x / y).imK = 0; simp [div_eq_mul_inv, Quaternion.inv_def, h1, h2, h3, h4]⟩)
    (fun _ _ hu h =>
      ((isClosed_eq Quaternion.continuous_imJ continuous_const).inter
        (isClosed_eq Quaternion.continuous_imK continuous_const)).mem_of_tendsto h
        (Eventually.of_forall hu)) h

variable (h1 : (1 : ℍ[ℝ]) ∈ U)
include h1

theorem one : Produced (modelH U) 1 := Produced.posit h1

theorem zero : Produced (modelH U) 0 := by simpa using sub (one h1) (one h1)

theorem neg {x : ℍ[ℝ]} (hx : Produced (modelH U) x) : Produced (modelH U) (-x) := by
  simpa using sub (zero h1) hx

theorem add {x y : ℍ[ℝ]} (hx : Produced (modelH U) x) (hy : Produced (modelH U) y) :
    Produced (modelH U) (x + y) := by simpa using sub hx (neg h1 hy)

theorem mul {x y : ℍ[ℝ]} (hx : Produced (modelH U) x) (hy : Produced (modelH U) y) :
    Produced (modelH U) (x * y) := by simpa using div hx (div (one h1) hy)

theorem natCast (n : ℕ) : Produced (modelH U) (n : ℍ[ℝ]) := by
  induction n with
  | zero => simpa using zero h1
  | succ n ih => simpa using add h1 ih (one h1)

theorem intCast (m : ℤ) : Produced (modelH U) (m : ℍ[ℝ]) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using natCast h1 n
  · simpa using neg h1 (natCast h1 n)

theorem ratCast (q : ℚ) : Produced (modelH U) (q : ℍ[ℝ]) := by
  rw [Rat.cast_def]
  exact div (intCast h1 _) (natCast h1 _)

theorem ofReal (x : ℝ) : Produced (modelH U) (x : ℍ[ℝ]) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (Rat.isDenseEmbedding_coe_real.dense x)
  refine lim (u := fun n => ((u n : ℝ) : ℍ[ℝ])) (fun n => ?_)
    ((Quaternion.continuous_coe.tendsto x).comp hlim)
  obtain ⟨q, hq⟩ := hu n
  rw [← hq, show ((q : ℝ) : ℍ[ℝ]) = (q : ℍ[ℝ]) from map_ratCast (algebraMap ℝ ℍ[ℝ]) q]
  exact ratCast h1 q

end ModelH

/-- **Further axes.** Positing a third unit `j`, the same four operations produce every
quaternion. -/
theorem three_axes (q : ℍ[ℝ]) : Produced (modelH {1, qi, qj}) q := by
  have h1 : (1 : ℍ[ℝ]) ∈ ({1, qi, qj} : Set ℍ[ℝ]) := by simp
  have hi : Produced (modelH {1, qi, qj}) qi := Produced.posit (by simp [modelH])
  have hj : Produced (modelH {1, qi, qj}) qj := Produced.posit (by simp [modelH])
  have h := ModelH.add h1 (ModelH.add h1 (ModelH.add h1 (ModelH.ofReal h1 q.re)
    (ModelH.mul h1 (ModelH.ofReal h1 q.imI) hi)) (ModelH.mul h1 (ModelH.ofReal h1 q.imJ) hj))
    (ModelH.mul h1 (ModelH.ofReal h1 q.imK) (ModelH.mul h1 hi hj))
  have e : (q.re : ℍ[ℝ]) + q.imI * qi + q.imJ * qj + q.imK * (qi * qj) = q := by
    ext <;> simp [qi, qj]
  rwa [e] at h

/-- `j` is a new axis: it is not produced from `1` and `i`. -/
theorem j_not_from_one_i : ¬ Produced (modelH {1, qi}) qj := fun h => by
  have := (ModelH.imJ_imK_eq_zero (by
    rintro x (rfl | rfl)
    · simp
    · simp [qi]) h).1
  simp [qj] at this

/-- The price of the third axis: multiplication is no longer commutative. -/
theorem price_of_the_third_axis : qi * qj ≠ qj * qi := fun h => by
  have := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp [qi, qj] at this
  norm_num at this

end Dao42
