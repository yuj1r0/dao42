module

public import Dao42.Conjecture

/-!
# The order of the steps

`Dao42.Basic` proves that no step can be dropped (`verse42`). This file asks a different
question: can the steps be taken in another order?

After the posit, each of difference, ratio and casting can be on or off. That gives eight
combinations. This file computes what each one produces.

| steps in force           | produced            | name here   |
| :----------------------- | :------------------ | :---------- |
| posit                    | `{1, i}`            | `One`       |
| posit, cast              | `{1, i}`            | `OneCast`   |
| posit, ratio             | `{1, -1, i, -i}`    | `Ratio`     |
| posit, ratio, cast       | `{1, -1, i, -i}`    | `RatioCast` |
| posit, difference        | `ℤ[i]`              | `Two`       |
| posit, difference, cast  | `ℤ[i]`              | `TwoCast`   |
| posit, difference, ratio | `ℚ(i)`              | `Three`     |
| all four                 | `ℂ`                 | `AllThings` |

In the first three pairs of rows casting changes nothing. Only in the last pair does it produce
something new.

* `one_iff`, `ratio_iff`, `two_iff`, `three_iff` and their `Cast` versions: the eight rows.
* `cast_must_be_last`: casting produces something new only when difference and ratio are both
  in force. Taken any earlier, it is an empty step.
* `road_differ_first`, `road_ratio_first`: the two orders in which every step produces something
  new. In both, casting is last. Difference and ratio may be exchanged.
* `fourUnits_eq`: what ratio alone produces is exactly the Gaussian integers on the unit circle.

Read in reverse, the same table is about giving steps up. If every step given up is to lose a
number, casting has to be given up first.
-/

@[expose] public section

open Filter Topology Complex

namespace Dao42

/-! ## 1. The four extra corners -/

/-- Posit and casting. -/
noncomputable def OneCast : Steps ℂ := (model {1, I}).noDiffer.noCouple

/-- Posit and ratio. -/
noncomputable def Ratio : Steps ℂ := (model {1, I}).noDiffer.noCast

/-- Posit, ratio and casting. -/
noncomputable def RatioCast : Steps ℂ := (model {1, I}).noDiffer

/-- Posit, difference and casting. -/
noncomputable def TwoCast : Steps ℂ := (model {1, I}).noCouple

/-! ## 2. Posit alone, with or without casting: `{1, i}` -/

theorem isClosed_one_I : IsClosed ({1, I} : Set ℂ) :=
  Set.Finite.isClosed (by simp)

/-- Posit and casting produce only the two posited units. -/
theorem oneCast_iff (z : ℂ) : Produced OneCast z ↔ z ∈ ({1, I} : Set ℂ) :=
  ⟨fun h => Produced.mem (S := OneCast) (C := ({1, I} : Set ℂ)) (fun _ hx => hx)
      (fun _ hx _ _ => hx) (fun _ hx _ _ => hx)
      (fun _ _ hu h => isClosed_one_I.mem_of_tendsto h (Eventually.of_forall hu)) h,
    fun h => Produced.posit h⟩

/-- The posit alone produces only the two posited units. -/
theorem one_iff (z : ℂ) : Produced One z ↔ z ∈ ({1, I} : Set ℂ) :=
  ⟨fun h => (oneCast_iff z).mp (Produced.of_noCast (S := OneCast) h), fun h => Produced.posit h⟩

/-! ## 3. Ratio, with or without casting: the four units -/

/-- The four units `1, -1, i, -i`. -/
def fourUnits : Set ℂ := {1, -1, I, -I}

theorem isClosed_fourUnits : IsClosed fourUnits :=
  Set.Finite.isClosed (by simp [fourUnits])

theorem fourUnits_div : ∀ x ∈ fourUnits, ∀ y ∈ fourUnits, x / y ∈ fourUnits := by
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
    simp [fourUnits, div_eq_mul_inv]

/-- Without difference, only the four units are produced, even with casting. -/
theorem fourUnits_of_noDiffer {z : ℂ} (h : Produced RatioCast z) : z ∈ fourUnits :=
  Produced.mem (S := RatioCast) (C := fourUnits)
    (by rintro x (rfl | rfl) <;> simp [fourUnits])
    (fun _ hx _ _ => hx) fourUnits_div
    (fun _ _ hu h => isClosed_fourUnits.mem_of_tendsto h (Eventually.of_forall hu)) h

theorem ratio_one : Produced Ratio 1 :=
  Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)

theorem ratio_I : Produced Ratio I :=
  Produced.posit (show I ∈ ({1, I} : Set ℂ) by simp)

/-- `-i = 1 / i`. -/
theorem ratio_neg_I : Produced Ratio (-I) := by
  have h : Produced Ratio (1 / I) := Produced.couple (S := Ratio) ratio_one ratio_I
  have e : (1 / I : ℂ) = -I := by simp
  exact e ▸ h

/-- `-1 = (-i) / i`. -/
theorem ratio_neg_one : Produced Ratio (-1) := by
  have h : Produced Ratio (-I / I) := Produced.couple (S := Ratio) ratio_neg_I ratio_I
  have e : (-I / I : ℂ) = -1 := by simp
  exact e ▸ h

/-- Posit and ratio produce exactly the four units. -/
theorem ratio_iff (z : ℂ) : Produced Ratio z ↔ z ∈ fourUnits := by
  refine ⟨fun h => fourUnits_of_noDiffer (Produced.of_noCast (S := RatioCast) h), ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  exacts [ratio_one, ratio_neg_one, ratio_I, ratio_neg_I]

/-- Posit, ratio and casting produce exactly the four units. -/
theorem ratioCast_iff (z : ℂ) : Produced RatioCast z ↔ z ∈ fourUnits :=
  ⟨fourUnits_of_noDiffer, fun h => Produced.of_noCast (S := RatioCast) ((ratio_iff z).mpr h)⟩

/-! ## 4. Difference, with or without casting: the Gaussian integers -/

theorem two_one : Produced Two 1 :=
  Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)

theorem two_I : Produced Two I :=
  Produced.posit (show I ∈ ({1, I} : Set ℂ) by simp)

theorem two_sub {x y : ℂ} (hx : Produced Two x) (hy : Produced Two y) : Produced Two (x - y) :=
  Produced.differ (S := Two) hx hy

theorem two_zero : Produced Two 0 := by simpa using two_sub two_one two_one

theorem two_neg {x : ℂ} (hx : Produced Two x) : Produced Two (-x) := by
  simpa using two_sub two_zero hx

theorem two_add {x y : ℂ} (hx : Produced Two x) (hy : Produced Two y) : Produced Two (x + y) := by
  simpa using two_sub hx (two_neg hy)

theorem two_natMul {x : ℂ} (hx : Produced Two x) (n : ℕ) : Produced Two ((n : ℂ) * x) := by
  induction n with
  | zero => simpa using two_zero
  | succ n ih =>
    have h := two_add ih hx
    have e : (n : ℂ) * x + x = ((n + 1 : ℕ) : ℂ) * x := by push_cast; ring
    exact e ▸ h

theorem two_intMul {x : ℂ} (hx : Produced Two x) (m : ℤ) : Produced Two ((m : ℂ) * x) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using two_natMul hx n
  · simpa using two_neg (two_natMul hx n)

/-- Posit and difference produce exactly the Gaussian integers. -/
theorem two_iff (z : ℂ) : Produced Two z ↔ z ∈ gaussInt := by
  refine ⟨fun h => gaussInt_of_noCouple (Produced.of_noCast (S := TwoCast) h), ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hz : z = (a : ℂ) * 1 + (b : ℂ) * I := by
    apply Complex.ext <;> simp [ha, hb]
  rw [hz]
  exact two_add (two_intMul two_one a) (two_intMul two_I b)

/-- Posit, difference and casting produce exactly the Gaussian integers. -/
theorem twoCast_iff (z : ℂ) : Produced TwoCast z ↔ z ∈ gaussInt :=
  ⟨gaussInt_of_noCouple, fun h => Produced.of_noCast (S := TwoCast) ((two_iff z).mpr h)⟩

/-! ## 5. Difference and ratio: the rational points -/

theorem three_one : Produced Three 1 :=
  Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)

theorem three_I : Produced Three I :=
  Produced.posit (show I ∈ ({1, I} : Set ℂ) by simp)

theorem three_sub {x y : ℂ} (hx : Produced Three x) (hy : Produced Three y) :
    Produced Three (x - y) :=
  Produced.differ (S := Three) hx hy

theorem three_div {x y : ℂ} (hx : Produced Three x) (hy : Produced Three y) :
    Produced Three (x / y) :=
  Produced.couple (S := Three) hx hy

theorem three_zero : Produced Three 0 := by simpa using three_sub three_one three_one

theorem three_neg {x : ℂ} (hx : Produced Three x) : Produced Three (-x) := by
  simpa using three_sub three_zero hx

theorem three_add {x y : ℂ} (hx : Produced Three x) (hy : Produced Three y) :
    Produced Three (x + y) := by
  simpa using three_sub hx (three_neg hy)

/-- `x * y = x / (1 / y)`. -/
theorem three_mul {x y : ℂ} (hx : Produced Three x) (hy : Produced Three y) :
    Produced Three (x * y) := by
  simpa using three_div hx (three_div three_one hy)

theorem three_natCast (n : ℕ) : Produced Three (n : ℂ) := by
  induction n with
  | zero => simpa using three_zero
  | succ n ih => simpa using three_add ih three_one

theorem three_intCast (m : ℤ) : Produced Three (m : ℂ) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using three_natCast n
  · simpa using three_neg (three_natCast n)

theorem three_ratCast (q : ℚ) : Produced Three (q : ℂ) := by
  rw [Rat.cast_def]
  exact three_div (three_intCast _) (three_natCast _)

/-- Posit, difference and ratio produce exactly `ℚ(i)`, the points with rational coordinates. -/
theorem three_iff (z : ℂ) : Produced Three z ↔ z ∈ ratPts := by
  refine ⟨fun h => ratPts_of_noCast h, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hz : z = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [ha, hb]
  rw [hz]
  exact three_add (three_ratCast a) (three_mul (three_ratCast b) three_I)

/-! ## 6. Casting must be last -/

/-- Casting right after the posit produces nothing new. -/
theorem cast_idle_at_one (z : ℂ) : Produced OneCast z ↔ Produced One z :=
  (oneCast_iff z).trans (one_iff z).symm

/-- Casting after difference alone produces nothing new. -/
theorem cast_idle_at_two (z : ℂ) : Produced TwoCast z ↔ Produced Two z :=
  (twoCast_iff z).trans (two_iff z).symm

/-- Casting after ratio alone produces nothing new. -/
theorem cast_idle_at_ratio (z : ℂ) : Produced RatioCast z ↔ Produced Ratio z :=
  (ratioCast_iff z).trans (ratio_iff z).symm

/-- **Casting must be last.** Of the four places where casting can be switched on, three produce
nothing new: after the posit, after difference alone, after ratio alone. Only after both
difference and ratio does 三生萬物 hold. -/
theorem cast_must_be_last :
    ¬ (One 生 OneCast) ∧ ¬ (Two 生 TwoCast) ∧ ¬ (Ratio 生 RatioCast) ∧ Three 生 AllThings :=
  ⟨fun h => by
      obtain ⟨-, z, hz, hnz⟩ := h
      exact hnz ((cast_idle_at_one z).mp hz),
    fun h => by
      obtain ⟨-, z, hz, hnz⟩ := h
      exact hnz ((cast_idle_at_two z).mp hz),
    fun h => by
      obtain ⟨-, z, hz, hnz⟩ := h
      exact hnz ((cast_idle_at_ratio z).mp hz),
    three_all⟩

/-! ## 7. The two roads -/

/-- The road of the verse: difference, then ratio, then casting. -/
theorem road_differ_first : One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings :=
  ⟨one_two, two_three, three_all⟩

/-- One produced Ratio. The new number is `-i = 1 / i`. -/
theorem one_ratio : One 生 Ratio := by
  refine ⟨fun z hz => Produced.of_noCouple (S := Ratio) hz, -I, ratio_neg_I, fun h => ?_⟩
  have h' := (one_iff _).mp h
  simp [Complex.ext_iff] at h'
  norm_num at h'

/-- Ratio produced Three. The new number is `0 = 1 - 1`. -/
theorem ratio_three : Ratio 生 Three := by
  refine ⟨fun z hz => Produced.of_noDiffer (S := Three) hz, 0, ?_, fun h => ?_⟩
  · have h1 : Produced Three 1 := Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)
    have h0 : Produced Three (1 - 1) := Produced.differ (S := Three) h1 h1
    simpa using h0
  · have h' := (ratio_iff _).mp h
    simp [fourUnits, Complex.ext_iff] at h'

/-- The other road: ratio, then difference, then casting. Every step produces something new. -/
theorem road_ratio_first : One 生 Ratio ∧ Ratio 生 Three ∧ Three 生 AllThings :=
  ⟨one_ratio, ratio_three, three_all⟩

/-! ## 8. Ratio alone sits inside difference alone -/

theorem fourUnits_subset_gaussInt : fourUnits ⊆ gaussInt := by
  rintro z (rfl | rfl | rfl | rfl)
  · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨-1, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · exact ⟨⟨0, by simp⟩, ⟨-1, by simp⟩⟩

/-- Everything ratio alone produces, difference alone produces too. -/
theorem ratio_le_two {z : ℂ} (h : Produced Ratio z) : Produced Two z :=
  (two_iff z).mpr (fourUnits_subset_gaussInt ((ratio_iff z).mp h))

/-- What ratio alone produces is exactly the Gaussian integers on the unit circle. -/
theorem fourUnits_eq : fourUnits = {z | z ∈ gaussInt ∧ ‖z‖ = 1} := by
  ext z
  refine ⟨fun h => ⟨fourUnits_subset_gaussInt h, ?_⟩, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hn⟩
    have hsq : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn]; norm_num
    rw [← ha, ← hb] at hsq
    have hab : a * a + b * b = 1 := by exact_mod_cast hsq
    have ha1 : -1 ≤ a := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a + 1)]
    have ha2 : a ≤ 1 := by nlinarith [mul_self_nonneg b, mul_self_nonneg (a - 1)]
    have hb1 : -1 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b + 1)]
    have hb2 : b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg (b - 1)]
    have hre : z.re = a := ha.symm
    have him : z.im = b := hb.symm
    interval_cases a <;> interval_cases b <;>
      first
        | (exfalso; revert hab; norm_num; done)
        | (simp [fourUnits, Complex.ext_iff, hre, him])

end Dao42
