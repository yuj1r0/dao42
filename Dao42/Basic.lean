module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Sequences
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Dao De Jing 42, read as a statement about number

> 道生一，一生二，二生三，三生萬物。
> The Dao produced One; One produced Two; Two produced Three; Three produced All things.

The interpretation is not assumed. It is stated as an axiom system and then satisfied.

* **Axioms** (`Steps`, `Produced`, `Verse`). Four abstract operations on a type of numbers, one per
  line of the verse: `posit`, `differ`, `couple`, `cast`. The axioms never say what the operations
  are. They say that the four together produce every number and that none of them can be dropped.
* **Theorem** (`verse42`). On `ℂ` the axioms hold for adjunction (the posited units `1` and `i`),
  difference, ratio and limit. Addition and multiplication are derived operations
  (`Model.add`, `Model.mul`).
* **The tower** (`nothing_from_nothing`, `one_axis`, `two_axes`). No posit produces nothing; the
  unit `1` produces exactly the real axis; `i` is unreachable until it is posited.

`#print axioms Dao42.verse42` reports only `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Complex

namespace Dao42

/-! ## 1. The axioms -/

/-- Four operations on a type `N` of numbers, one per line of the verse. -/
structure Steps (N : Type) where
  /-- 道生一 · *positing*: the units put into existence by decision, one per axis. -/
  posit : Set N
  /-- 一生二 · *difference*: a number made from two numbers. -/
  differ : N → N → N
  /-- 二生三 · *coupling*: a second, independent way to make a number from two. -/
  couple : N → N → N
  /-- 三生萬物 · *casting*: `cast u x` says that the sequence `u` casts `x`. -/
  cast : (ℕ → N) → N → Prop

/-- The numbers produced by the four steps. -/
inductive Produced {N : Type} (S : Steps N) : N → Prop
  | posit {x : N} : x ∈ S.posit → Produced S x
  | differ {x y : N} : Produced S x → Produced S y → Produced S (S.differ x y)
  | couple {x y : N} : Produced S x → Produced S y → Produced S (S.couple x y)
  | cast {u : ℕ → N} {x : N} : (∀ n, Produced S (u n)) → S.cast u x → Produced S x

namespace Steps

variable {N : Type} (S : Steps N)

/-- `S` with its posited units replaced by `U`. -/
def withPosit (U : Set N) : Steps N := { S with posit := U }

/-- `S` with difference switched off. -/
def noDiffer : Steps N := { S with differ := fun x _ => x }

/-- `S` with coupling switched off. -/
def noCouple : Steps N := { S with couple := fun x _ => x }

/-- `S` with casting switched off. -/
def noCast : Steps N := { S with cast := fun _ _ => False }

end Steps

/-- **The axioms.** The four steps create all numbers, and none of the four can be dropped. -/
structure Verse {N : Type} (S : Steps N) : Prop where
  /-- 三生萬物: every number is produced. -/
  all : ∀ x, Produced S x
  /-- 道生一 is irreducible: some posited unit is a new axis, not produced from the remaining
  units by the other three steps. -/
  new_axis : ∃ a ∈ S.posit, (S.posit \ {a}).Nonempty ∧ ¬ Produced (S.withPosit (S.posit \ {a})) a
  /-- 一生二 cannot be dropped. -/
  differ_needed : ∃ x, ¬ Produced S.noDiffer x
  /-- 二生三 cannot be dropped. -/
  couple_needed : ∃ x, ¬ Produced S.noCouple x
  /-- 三生萬物 cannot be dropped. -/
  cast_needed : ∃ x, ¬ Produced S.noCast x

/-- Induction: a set closed under the four steps contains everything they produce. -/
theorem Produced.mem {N : Type} {S : Steps N} {C : Set N} (hp : S.posit ⊆ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, S.differ x y ∈ C) (hc : ∀ x ∈ C, ∀ y ∈ C, S.couple x y ∈ C)
    (hl : ∀ u x, (∀ n, u n ∈ C) → S.cast u x → x ∈ C) {z : N} (h : Produced S z) : z ∈ C := by
  induction h with
  | posit hx => exact hp hx
  | differ _ _ ihx ihy => exact hd _ ihx _ ihy
  | couple _ _ ihx ihy => exact hc _ ihx _ ihy
  | cast _ hu ih => exact hl _ _ ih hu

/-- 道 before 一: with nothing posited, nothing is produced, whatever the other three steps are. -/
theorem nothing_from_nothing {N : Type} {S : Steps N} (h : S.posit = ∅) (z : N) :
    ¬ Produced S z := fun hz =>
  Produced.mem (S := S) (C := ∅) (by simp [h]) (by simp) (by simp) (fun _ _ hu _ => hu 0) hz

/-! ## 2. The model: adjunction, difference, ratio, limit -/

/-- The four steps on `ℂ`: posited units `U`, difference `x - y`, ratio `x / y`, limit. -/
noncomputable def model (U : Set ℂ) : Steps ℂ where
  posit := U
  differ x y := x - y
  couple x y := x / y
  cast u x := Tendsto u atTop (𝓝 x)

namespace Model

variable {U : Set ℂ}

theorem sub {x y : ℂ} (hx : Produced (model U) x) (hy : Produced (model U) y) :
    Produced (model U) (x - y) := Produced.differ hx hy

theorem div {x y : ℂ} (hx : Produced (model U) x) (hy : Produced (model U) y) :
    Produced (model U) (x / y) := Produced.couple hx hy

theorem lim {u : ℕ → ℂ} {x : ℂ} (hu : ∀ n, Produced (model U) (u n))
    (h : Tendsto u atTop (𝓝 x)) : Produced (model U) x := Produced.cast hu h

/-- If every posited unit is real, everything produced is real. -/
theorem im_eq_zero (hU : ∀ x ∈ U, x.im = 0) {z : ℂ} (h : Produced (model U) z) : z.im = 0 :=
  Produced.mem (S := model U) (C := {z | z.im = 0}) hU
    (fun x hx y hy => by
      show (x - y).im = 0
      rw [sub_im, show x.im = 0 from hx, show y.im = 0 from hy, sub_zero])
    (fun x hx y hy => by
      show (x / y).im = 0
      rw [div_im, show x.im = 0 from hx, show y.im = 0 from hy]; simp)
    (fun _ _ hu h => (isClosed_eq continuous_im continuous_const).mem_of_tendsto h
      (Eventually.of_forall hu)) h

variable (h1 : (1 : ℂ) ∈ U)
include h1

theorem one : Produced (model U) 1 := Produced.posit h1

theorem zero : Produced (model U) 0 := by simpa using sub (one h1) (one h1)

theorem neg {x : ℂ} (hx : Produced (model U) x) : Produced (model U) (-x) := by
  simpa using sub (zero h1) hx

/-- Addition is derived from difference: `x + y = x - (0 - y)`. -/
theorem add {x y : ℂ} (hx : Produced (model U) x) (hy : Produced (model U) y) :
    Produced (model U) (x + y) := by simpa using sub hx (neg h1 hy)

/-- Multiplication is derived from ratio: `x * y = x / (1 / y)`. -/
theorem mul {x y : ℂ} (hx : Produced (model U) x) (hy : Produced (model U) y) :
    Produced (model U) (x * y) := by simpa using div hx (div (one h1) hy)

theorem natCast (n : ℕ) : Produced (model U) (n : ℂ) := by
  induction n with
  | zero => simpa using zero h1
  | succ n ih => simpa using add h1 ih (one h1)

theorem intCast (m : ℤ) : Produced (model U) (m : ℂ) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using natCast h1 n
  · simpa using neg h1 (natCast h1 n)

/-- Ratios of integers. -/
theorem ratCast (q : ℚ) : Produced (model U) (q : ℂ) := by
  rw [Rat.cast_def]
  exact div (intCast h1 _) (natCast h1 _)

/-- Limits of ratios: the whole real axis, irrationals included. -/
theorem ofReal (x : ℝ) : Produced (model U) (x : ℂ) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (Rat.isDenseEmbedding_coe_real.dense x)
  refine lim (u := fun n => ((u n : ℝ) : ℂ)) (fun n => ?_)
    ((continuous_ofReal.tendsto x).comp hlim)
  obtain ⟨q, hq⟩ := hu n
  rw [← hq]
  simpa using ratCast h1 q

end Model

/-! ## 3. The tower: 道 → 一 → … -/

/-- 一: from the single posited unit `1`, the other three steps produce exactly the real axis. -/
theorem one_axis (z : ℂ) : Produced (model {1}) z ↔ z.im = 0 := by
  refine ⟨Model.im_eq_zero (by simp), fun h => ?_⟩
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [hz]
  exact Model.ofReal (by simp) z.re

/-- So `i` is not on that axis: it cannot be defined from `1` by the other three steps. -/
theorem I_not_from_one : ¬ Produced (model {1}) I := fun h => by
  simpa using (one_axis I).mp h

/-- Positing `i` as well produces every number. -/
theorem two_axes (z : ℂ) : Produced (model {1, I}) z := by
  have h1 : (1 : ℂ) ∈ ({1, I} : Set ℂ) := by simp
  have h := Model.add h1 (Model.ofReal h1 z.re)
    (Model.mul h1 (Model.ofReal h1 z.im) (Produced.posit (x := I) (by simp [model])))
  rwa [re_add_im] at h

/-! ## 4. No step can be dropped -/

/-- Without difference, everything produced has absolute value `1`. -/
theorem norm_eq_one_of_noDiffer {z : ℂ} (h : Produced (model {1, I}).noDiffer z) : ‖z‖ = 1 :=
  Produced.mem (S := (model {1, I}).noDiffer) (C := {z | ‖z‖ = 1})
    (by rintro x (rfl | rfl) <;> simp)
    (fun _ hx _ _ => hx)
    (fun x hx y hy => by
      show ‖x / y‖ = 1
      rw [norm_div, show ‖x‖ = 1 from hx, show ‖y‖ = 1 from hy, div_one])
    (fun _ _ hu h => (isClosed_eq continuous_norm continuous_const).mem_of_tendsto h
      (Eventually.of_forall hu)) h

/-- The Gaussian integers `ℤ[i]`. -/
def gaussInt : Set ℂ := {z | (∃ a : ℤ, (a : ℝ) = z.re) ∧ ∃ b : ℤ, (b : ℝ) = z.im}

theorem isClosed_gaussInt : IsClosed gaussInt :=
  (Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_re).inter
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_im)

theorem one_I_subset_gaussInt : ({1, I} : Set ℂ) ⊆ gaussInt := by
  rintro x (rfl | rfl)
  · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem gaussInt_sub : ∀ x ∈ gaussInt, ∀ y ∈ gaussInt, x - y ∈ gaussInt := by
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ y ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨a - c, by simp [ha, hc]⟩, ⟨b - d, by simp [hb, hd]⟩⟩

/-- Without coupling, only Gaussian integers are produced. -/
theorem gaussInt_of_noCouple {z : ℂ} (h : Produced (model {1, I}).noCouple z) : z ∈ gaussInt :=
  Produced.mem (S := (model {1, I}).noCouple) (C := gaussInt) one_I_subset_gaussInt gaussInt_sub
    (fun _ hx _ _ => hx)
    (fun _ _ hu h => isClosed_gaussInt.mem_of_tendsto h (Eventually.of_forall hu)) h

/-- The four steps with product in place of ratio. -/
noncomputable def productModel (U : Set ℂ) : Steps ℂ := { model U with couple := fun x y => x * y }

/-- Product is not enough: with `x * y` as the coupling, only Gaussian integers are produced.
Ratio is to multiplication what difference is to addition. -/
theorem gaussInt_of_product {z : ℂ} (h : Produced (productModel {1, I}) z) : z ∈ gaussInt :=
  Produced.mem (S := productModel {1, I}) (C := gaussInt) one_I_subset_gaussInt gaussInt_sub
    (by
      rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ y ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a * c - b * d, by show _ = (x * y).re; simp [ha, hb, hc, hd]⟩,
        ⟨a * d + b * c, by show _ = (x * y).im; simp [ha, hb, hc, hd]⟩⟩)
    (fun _ _ hu h => isClosed_gaussInt.mem_of_tendsto h (Eventually.of_forall hu)) h

theorem half_not_gaussInt : ((1 / 2 : ℝ) : ℂ) ∉ gaussInt := by
  rintro ⟨⟨a, ha⟩, -⟩
  have h : (2 : ℝ) * a = 1 := by rw [ha, ofReal_re]; norm_num
  have h' : (2 : ℤ) * a = 1 := by exact_mod_cast h
  omega

theorem product_not_enough : ¬ ∀ z, Produced (productModel {1, I}) z := fun h =>
  half_not_gaussInt (gaussInt_of_product (h _))

/-- The numbers with rational coordinates, `ℚ(i)`. -/
def ratPts : Set ℂ := {z | (∃ a : ℚ, (a : ℝ) = z.re) ∧ ∃ b : ℚ, (b : ℝ) = z.im}

/-- Without casting, only numbers with rational coordinates are produced. -/
theorem ratPts_of_noCast {z : ℂ} (h : Produced (model {1, I}).noCast z) : z ∈ ratPts :=
  Produced.mem (S := (model {1, I}).noCast) (C := ratPts)
    (by
      rintro x (rfl | rfl)
      · exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      · exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
    (by
      rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ y ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨⟨a - c, by show _ = (x - y).re; simp [ha, hc]⟩,
        ⟨b - d, by show _ = (x - y).im; simp [hb, hd]⟩⟩)
    (by
      rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ y ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      refine ⟨⟨a * c / (c * c + d * d) + b * d / (c * c + d * d), ?_⟩,
        ⟨b * c / (c * c + d * d) - a * d / (c * c + d * d), ?_⟩⟩
      · show _ = (x / y).re
        rw [div_re, normSq_apply, ← ha, ← hb, ← hc, ← hd]; push_cast; rfl
      · show _ = (x / y).im
        rw [div_im, normSq_apply, ← ha, ← hb, ← hc, ← hd]; push_cast; rfl)
    (fun _ _ _ h => h.elim) h

theorem sqrt_two_not_ratPts : ((√2 : ℝ) : ℂ) ∉ ratPts := by
  rintro ⟨⟨q, hq⟩, -⟩
  exact irrational_sqrt_two.ne_rat q (by simpa using hq.symm)

/-! ## 5. The verse -/

/-- **Dao De Jing 42.** Adjunction (`1`, `i`), difference, ratio and limit satisfy the axioms:
they create every complex number, `i` is a new axis, and no step can be dropped. -/
theorem verse42 : Verse (model {1, I}) where
  all := two_axes
  new_axis := by
    refine ⟨I, by simp [model], ⟨1, by simp [model, Complex.ext_iff]⟩, fun h => ?_⟩
    have h' : Produced (model (({1, I} : Set ℂ) \ {I})) I := h
    have := Model.im_eq_zero (by
      rintro x ⟨hx | hx, hxI⟩
      · simp [hx]
      · exact absurd hx hxI) h'
    simp at this
  differ_needed := ⟨0, fun h => by simpa using norm_eq_one_of_noDiffer h⟩
  couple_needed := ⟨_, fun h => half_not_gaussInt (gaussInt_of_noCouple h)⟩
  cast_needed := ⟨_, fun h => sqrt_two_not_ratPts (ratPts_of_noCast h)⟩

/-- There exist four step operations that create all numbers. -/
theorem exists_verse : ∃ S : Steps ℂ, Verse S := ⟨_, verse42⟩

end Dao42
