module

public import Dao42.Basic

/-!
# Use cases: the four steps as a proof principle

The axioms of `Dao42.Basic` are not only satisfied, they are useful.

* **Rigidity** (`rigidity`). Proved for abstract steps, with no operation ever defined: if the
  four steps create all numbers, a map that respects them is determined by where it sends the
  posited units.
* **The twin, derived** (`id_or_conj`, `fixes_real`). On `ℂ` this leaves exactly two maps, the
  identity and conjugation, chosen by the image of `i`. On the real axis it leaves one.
* **One induction for all numbers** (`cauchy`, `linear_of_commutes_I`). The ladder
  `ℕ → ℤ → ℚ → ℝ → ℂ` is climbed once, inside `Produced`. Cauchy's functional equation follows:
  a continuous additive map commutes with all real scalars, and with all complex scalars as soon
  as it commutes with the posited unit `i`.
-/

@[expose] public section

open Filter Topology Complex
open scoped ComplexConjugate

namespace Dao42

/-! ## 1. Rigidity -/

/-- A map that respects the four steps. -/
structure Respects {N M : Type} (S : Steps N) (T : Steps M) (f : N → M) : Prop where
  differ : ∀ x y, f (S.differ x y) = T.differ (f x) (f y)
  couple : ∀ x y, f (S.couple x y) = T.couple (f x) (f y)
  cast : ∀ u x, S.cast u x → T.cast (f ∘ u) (f x)

/-- **Rigidity.** If the four steps create all numbers, then a map respecting the steps is
determined by where it sends the posited units. Casting in the target is assumed to be
single-valued: a sequence casts at most one number. -/
theorem rigidity {N M : Type} {S : Steps N} {T : Steps M} (hall : ∀ x, Produced S x)
    (huniq : ∀ u x y, T.cast u x → T.cast u y → x = y) {f g : N → M}
    (hf : Respects S T f) (hg : Respects S T g) (h : ∀ a ∈ S.posit, f a = g a) : f = g := by
  funext z
  refine Produced.mem (C := {x | f x = g x}) h ?_ ?_ ?_ (hall z)
  · intro x hx y hy
    show f _ = g _
    rw [hf.differ, hg.differ, show f x = g x from hx, show f y = g y from hy]
  · intro x hx y hy
    show f _ = g _
    rw [hf.couple, hg.couple, show f x = g x from hx, show f y = g y from hy]
  · intro u x hu hux
    have hfg : f ∘ u = g ∘ u := funext fun n => hu n
    exact huniq _ _ _ (hf.cast u x hux) (hfg ▸ hg.cast u x hux)

/-! ## 2. The twin, derived -/

/-- A continuous map of `ℂ` that preserves difference and ratio respects the four steps. -/
theorem respects_model {U V : Set ℂ} {f : ℂ → ℂ} (hc : Continuous f)
    (hsub : ∀ x y, f (x - y) = f x - f y) (hdiv : ∀ x y, f (x / y) = f x / f y) :
    Respects (model U) (model V) f :=
  ⟨hsub, hdiv, fun _ x h => (hc.tendsto x).comp h⟩

/-- **The twin.** A continuous map of `ℂ` that preserves difference and ratio and fixes `1` is
the identity or complex conjugation. Which one is decided by the image of `i` alone. -/
theorem id_or_conj {f : ℂ → ℂ} (hc : Continuous f) (hsub : ∀ x y, f (x - y) = f x - f y)
    (hdiv : ∀ x y, f (x / y) = f x / f y) (h1 : f 1 = 1) : f = id ∨ f = conj := by
  have h0 : f 0 = 0 := by simpa [h1] using hsub 1 1
  have hneg : f (-1) = -1 := by simpa [h0, h1] using hsub 0 1
  have hinv : ∀ y, f y⁻¹ = (f y)⁻¹ := fun y => by simpa [h1] using hdiv 1 y
  have hmul : ∀ x y, f (x * y) = f x * f y := fun x y => by simpa [hinv] using hdiv x y⁻¹
  have hI : f I = I ∨ f I = -I :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [sq, ← hmul, I_mul_I, hneg, I_sq])
  have key : ∀ g : ℂ → ℂ, Respects (model {1, I}) (model {1, I}) g → g 1 = 1 → f I = g I →
      f = g := fun g hg hg1 hgI =>
    rigidity two_axes (fun _ _ _ h h' => tendsto_nhds_unique h h') (respects_model hc hsub hdiv) hg
      (by rintro a (rfl | rfl); exacts [h1.trans hg1.symm, hgI])
  rcases hI with h | h
  · exact Or.inl (key id (respects_model continuous_id (fun _ _ => rfl) fun _ _ => rfl) rfl h)
  · exact Or.inr (key conj (respects_model continuous_conj (fun x y => map_sub _ x y)
      fun x y => map_div₀ _ x y) (map_one _) (by simp [h]))

/-- On the real axis there is one posited unit and no freedom left: every real number is
fixed. -/
theorem fixes_real {f : ℂ → ℂ} (hc : Continuous f) (hsub : ∀ x y, f (x - y) = f x - f y)
    (hdiv : ∀ x y, f (x / y) = f x / f y) (h1 : f 1 = 1) (x : ℝ) : f x = x :=
  Produced.mem (S := model {1}) (C := {z | f z = z})
    (fun a ha => by rw [show a = 1 from ha]; exact h1)
    (fun x hx y hy => by
      show f (x - y) = x - y
      rw [hsub, show f x = x from hx, show f y = y from hy])
    (fun x hx y hy => by
      show f (x / y) = x / y
      rw [hdiv, show f x = x from hx, show f y = y from hy])
    (fun _ _ hu h => (isClosed_eq hc continuous_id).mem_of_tendsto h (Eventually.of_forall hu))
    ((one_axis x).mpr (ofReal_im x))

/-! ## 3. One induction for all numbers: Cauchy's functional equation -/

/-- For a continuous additive map `f`, the scalars `a` with `f (a * y) = a * f y` for all `y`
are closed under the four steps. So they contain everything the units produce. -/
theorem homogeneous_of_produced {f : ℂ → ℂ} (hc : Continuous f)
    (hadd : ∀ x y, f (x + y) = f x + f y) {U : Set ℂ} (hU : ∀ a ∈ U, ∀ y, f (a * y) = a * f y)
    {z : ℂ} (hz : Produced (model U) z) : ∀ y, f (z * y) = z * f y := by
  have h0 : f 0 = 0 := by simpa using hadd 0 0
  have hsub : ∀ x y, f (x - y) = f x - f y := fun x y => by
    have h := hadd (x - y) y
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  refine Produced.mem (S := model U) (C := {a | ∀ y, f (a * y) = a * f y}) hU ?_ ?_ ?_ hz
  · intro a ha b hb y
    show f ((a - b) * y) = (a - b) * f y
    rw [sub_mul, hsub, show f (a * y) = a * f y from ha y, show f (b * y) = b * f y from hb y,
      sub_mul]
  · intro a ha b hb y
    show f (a / b * y) = a / b * f y
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [h0]
    · have hy : f y = b * f (y / b) := by
        have h : f (b * (y / b)) = b * f (y / b) := hb (y / b)
        rwa [show b * (y / b) = y by field_simp] at h
      have ha' : f (a * (y / b)) = a * f (y / b) := ha (y / b)
      rw [show a / b * y = a * (y / b) by ring, ha', hy]
      field_simp
  · intro u a hu hua y
    have h1 : Tendsto (fun n => f (u n * y)) atTop (𝓝 (f (a * y))) :=
      (hc.tendsto _).comp (Tendsto.mul_const y hua)
    have h2 : Tendsto (fun n => u n * f y) atTop (𝓝 (a * f y)) := Tendsto.mul_const (f y) hua
    rw [show (fun n => f (u n * y)) = fun n => u n * f y from funext fun n => hu n y] at h1
    exact tendsto_nhds_unique h1 h2

/-- **Cauchy's functional equation.** A continuous additive map of `ℂ` commutes with every real
scalar. The ladder `ℕ → ℤ → ℚ → ℝ` is never climbed here: it is `one_axis`. -/
theorem cauchy {f : ℂ → ℂ} (hc : Continuous f) (hadd : ∀ x y, f (x + y) = f x + f y) (x : ℝ)
    (y : ℂ) : f (x * y) = x * f y :=
  homogeneous_of_produced hc hadd (U := {1}) (fun a ha y => by rw [show a = 1 from ha]; simp)
    ((one_axis x).mpr (ofReal_im x)) y

/-- **One check at the posit.** A continuous additive map that commutes with the posited unit
`i` is `ℂ`-linear. Real-linearity is free; complex-linearity costs one check. -/
theorem linear_of_commutes_I {f : ℂ → ℂ} (hc : Continuous f)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hI : ∀ y, f (I * y) = I * f y) (z : ℂ) :
    f z = z * f 1 := by
  have h := homogeneous_of_produced hc hadd (U := {1, I})
    (by
      rintro a (rfl | rfl) y
      · simp
      · exact hI y) (two_axes z) 1
  simpa using h

end Dao42
