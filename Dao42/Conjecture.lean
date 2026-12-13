module

public import Dao42.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

/-!
# The Dao De Jing 42 Conjecture, line by line

> 道生一，一生二，二生三，三生萬物。

`Dao42.Basic` states the reading as an axiom system and proves that it has a model. This file
states the conjecture as it is written, in four lines, and proves it as one proposition:

```
theorem dao_de_jing_42 (Dao : Sort u) :
    Dao 生 One ∧ One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings
```

* `One`, `Two`, `Three`, `AllThings` are the stages of the model: the posit alone; the posit and
  difference; the posit, difference and ratio; all four steps.
* `A 生 B` says that `B` has everything `A` has, and something more.
* `Dao` is a variable. It ranges over every type in every universe, the empty ones included, and
  it is never instantiated. Nothing in the proof depends on it (`dao_independence`).
-/

@[expose] public section

open Complex

namespace Dao42

universe u v

/-! ## Switching a step on only adds -/

theorem Produced.of_noDiffer {N : Type} {S : Steps N} {z : N} (h : Produced S.noDiffer z) :
    Produced S z :=
  Produced.mem (S := S.noDiffer) (C := {x | Produced S x}) (fun _ hx => Produced.posit hx)
    (fun _ hx _ _ => hx) (fun _ hx _ hy => Produced.couple hx hy)
    (fun _ _ hu h => Produced.cast hu h) h

theorem Produced.of_noCouple {N : Type} {S : Steps N} {z : N} (h : Produced S.noCouple z) :
    Produced S z :=
  Produced.mem (S := S.noCouple) (C := {x | Produced S x}) (fun _ hx => Produced.posit hx)
    (fun _ hx _ hy => Produced.differ hx hy) (fun _ hx _ _ => hx)
    (fun _ _ hu h => Produced.cast hu h) h

theorem Produced.of_noCast {N : Type} {S : Steps N} {z : N} (h : Produced S.noCast z) :
    Produced S z :=
  Produced.mem (S := S.noCast) (C := {x | Produced S x}) (fun _ hx => Produced.posit hx)
    (fun _ hx _ hy => Produced.differ hx hy) (fun _ hx _ hy => Produced.couple hx hy)
    (fun _ _ _ h => h.elim) h

/-! ## The stages -/

/-- 一. The posit alone. -/
noncomputable def One : Steps ℂ := (model {1, I}).noDiffer.noCouple.noCast

/-- 二. The posit and difference. -/
noncomputable def Two : Steps ℂ := (model {1, I}).noCouple.noCast

/-- 三. The posit, difference and ratio. -/
noncomputable def Three : Steps ℂ := (model {1, I}).noCast

/-- 萬物. All four steps. -/
noncomputable def AllThings : Steps ℂ := model {1, I}

/-! ## 生 -/

/-- `a 生 b`: `a` produced `b`. -/
class Sheng (α : Sort*) (β : Sort*) where
  /-- `a` produced `b`. -/
  sheng : α → β → Prop

@[inherit_doc] infix:50 " 生 " => Sheng.sheng

/-- Between stages: `B` has everything `A` has, and something more. -/
instance : Sheng (Steps ℂ) (Steps ℂ) where
  sheng A B := (∀ z, Produced A z → Produced B z) ∧ ∃ z, Produced B z ∧ ¬ Produced A z

/-- From the Dao: the stage has something. The definition does not inspect the Dao. It cannot:
nothing is known about it. -/
instance : Sheng (Sort u) (Steps ℂ) where
  sheng _ B := ∃ z, Produced B z

/-- Production composes. -/
theorem Sheng.trans {A B C : Steps ℂ} (hAB : A 生 B) (hBC : B 生 C) : A 生 C :=
  ⟨fun z hz => hBC.1 z (hAB.1 z hz), by
    obtain ⟨z, hzB, hzA⟩ := hAB.2
    exact ⟨z, hBC.1 z hzB, hzA⟩⟩

/-! ## The four lines -/

/-- 道生一. The Dao produced One. The new number is `1`. -/
theorem dao_one (Dao : Sort u) : Dao 生 One :=
  ⟨1, Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)⟩

/-- 一生二. One produced Two. The new number is `0 = 1 - 1`; One never leaves the unit circle. -/
theorem one_two : One 生 Two := by
  refine ⟨fun z hz => Produced.of_noDiffer (S := Two) hz, 0, ?_, fun h => ?_⟩
  · have h1 : Produced Two 1 := Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)
    have h0 : Produced Two (1 - 1) := Produced.differ (S := Two) h1 h1
    simpa using h0
  · have h' : Produced (model {1, I}).noDiffer 0 :=
      Produced.of_noCouple (Produced.of_noCast (S := (model {1, I}).noDiffer.noCouple) h)
    simpa using norm_eq_one_of_noDiffer h'

/-- 二生三. Two produced Three. The new number is `1/2`; Two never leaves `ℤ[i]`. -/
theorem two_three : Two 生 Three := by
  refine ⟨fun z hz => Produced.of_noCouple (S := Three) hz, ((1 / 2 : ℝ) : ℂ), ?_, fun h => ?_⟩
  · have h1 : Produced Three 1 := Produced.posit (show (1 : ℂ) ∈ ({1, I} : Set ℂ) by simp)
    have h0 : Produced Three (1 - 1) := Produced.differ (S := Three) h1 h1
    have hm : Produced Three (1 - 1 - 1) := Produced.differ (S := Three) h0 h1
    have h2 : Produced Three (1 - (1 - 1 - 1)) := Produced.differ (S := Three) h1 hm
    have hh : Produced Three (1 / (1 - (1 - 1 - 1))) := Produced.couple (S := Three) h1 h2
    have e : (1 / (1 - (1 - 1 - 1)) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    exact e ▸ hh
  · exact half_not_gaussInt (gaussInt_of_noCouple (Produced.of_noCast (S := (model {1, I}).noCouple) h))

/-- 三生萬物. Three produced All things. The new number is `√2`; Three never leaves `ℚ(i)`. -/
theorem three_all : Three 生 AllThings :=
  ⟨fun _ hz => Produced.of_noCast (S := AllThings) hz, ((√2 : ℝ) : ℂ), two_axes _,
    fun h => sqrt_two_not_ratPts (ratPts_of_noCast h)⟩

/-- **The Dao De Jing 42 Conjecture.** Whatever the Dao is: the Dao produced One, One produced
Two, Two produced Three, Three produced All things. -/
theorem dao_de_jing_42 (Dao : Sort u) :
    Dao 生 One ∧ One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings :=
  ⟨dao_one Dao, one_two, two_three, three_all⟩

/-! ## Consequences -/

/-- "All things" is all of them: every number is produced. -/
theorem all_things (z : ℂ) : Produced AllThings z := two_axes z

/-- **Independence of the Dao.** What the Dao is makes no difference. -/
theorem dao_independence (Dao : Sort u) (Dao' : Sort v) : (Dao 生 One) ↔ (Dao' 生 One) := Iff.rfl

/-- The conjecture holds if the Dao is nothing. -/
theorem dao_is_nothing : Empty 生 One ∧ One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings :=
  dao_de_jing_42 Empty

/-- The conjecture holds if the Dao is all things. -/
theorem dao_is_all_things : ℂ 生 One ∧ One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings :=
  dao_de_jing_42 ℂ

/-- The conjecture holds if the Dao is a contradiction. -/
theorem dao_is_a_contradiction : False 生 One ∧ One 生 Two ∧ Two 生 Three ∧ Three 生 AllThings :=
  dao_de_jing_42 False

/-- The lines compose: One produced All things. -/
theorem one_all : One 生 AllThings := Sheng.trans (Sheng.trans one_two two_three) three_all

/-- The Dao produced All things. -/
theorem dao_all (Dao : Sort u) : Dao 生 AllThings := ⟨1, all_things 1⟩

/-- The literal bound. 萬物 is "ten thousand things", and ten thousand distinct things are
produced. The bound is not sharp. -/
theorem ten_thousand_things :
    ∃ s : Finset ℂ, s.card = 10000 ∧ ∀ z ∈ s, Produced AllThings z :=
  ⟨(Finset.range 10000).image fun n : ℕ => (n : ℂ), by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range],
    fun z _ => all_things z⟩

end Dao42
