module

public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Supplement: the standard theorems behind the reading

One atom for addition against infinitely many for multiplication, unique factorization,
Ostrowski's theorem, adjunction of `i` as a universal property, the twin `i ↔ -i`. Most of these
are citations of Mathlib, restated so the reading can be checked line by line.
-/

@[expose] public section

open Complex

namespace Dao42

/-- 一生二. Difference has one atom: `1` generates every natural number additively. -/
theorem one_atom : AddSubmonoid.closure ({1} : Set ℕ) = ⊤ := Nat.addSubmonoidClosure_one

/-- 二生三. Coupling has many atoms: any set generating `ℕ` multiplicatively contains every
prime. -/
theorem prime_mem_of_closure_eq_top {S : Set ℕ} (hS : Submonoid.closure S = ⊤) {p : ℕ}
    (hp : p.Prime) : p ∈ S := by
  have key : ∀ n ∈ Submonoid.closure S, n.Prime → n ∈ S := by
    intro n hn
    induction hn using Submonoid.closure_induction with
    | mem x hx => exact fun _ => hx
    | one => exact fun h => absurd h Nat.not_prime_one
    | mul a b _ _ iha ihb =>
      intro hab
      rcases Nat.prime_mul_iff.mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · simpa using iha ha
      · simpa using ihb hb
  exact key p (hS ▸ Submonoid.mem_top p) hp

/-- …and there are infinitely many of them. -/
theorem primes_infinite : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime

/-- The coupling is distributivity: an operation on `ℕ` that distributes over addition on both
sides and sends `(1, 1)` to `1` is multiplication. -/
theorem coupling_is_mul (f : ℕ → ℕ → ℕ) (hl : ∀ a b c, f (a + b) c = f a c + f b c)
    (hr : ∀ a b c, f a (b + c) = f a b + f a c) (h1 : f 1 1 = 1) (a b : ℕ) : f a b = a * b := by
  have h0l : ∀ c, f 0 c = 0 := fun c => by have := hl 0 0 c; simp at this; omega
  have h0r : ∀ a, f a 0 = 0 := fun a => by have := hr a 0 0; simp at this; omega
  have h1r : ∀ b, f 1 b = b := fun b => by
    induction b with
    | zero => exact h0r 1
    | succ n ih => rw [hr, ih, h1]
  induction a with
  | zero => simp [h0l]
  | succ n ih => rw [hl, ih, h1r]; ring

/-- 三生萬物. Every positive integer is cast from the primes… -/
theorem cast_from_primes {n : ℕ} (hn : n ≠ 0) : (n.factorization.prod fun p k => p ^ k) = n :=
  Nat.prod_factorization_pow_eq_self hn

/-- …in exactly one way. -/
theorem cast_unique {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, a.factorization p = b.factorization p) : a = b :=
  Nat.eq_of_factorization_eq ha hb h

/-- The exponent of the prime `p` in the rational number `q`. -/
def expo (q : ℚ) (p : ℕ) : ℤ := q.num.natAbs.factorization p - q.den.factorization p

/-- A positive rational is determined by its integer exponents at the primes. -/
theorem rat_cast_unique {q r : ℚ} (hq : 0 < q) (hr : 0 < r) (h : ∀ p, expo q p = expo r p) :
    q = r := by
  have hqn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne'
  have hrn : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hr).ne'
  have key : q.num.natAbs * r.den = r.num.natAbs * q.den := by
    refine Nat.eq_of_factorization_eq (mul_ne_zero hqn r.den_ne_zero)
      (mul_ne_zero hrn q.den_ne_zero) fun p => ?_
    have hp := h p
    simp only [expo] at hp
    rw [Nat.factorization_mul hqn r.den_ne_zero, Nat.factorization_mul hrn q.den_ne_zero,
      Finsupp.add_apply, Finsupp.add_apply]
    omega
  rw [Rat.eq_iff_mul_eq_mul, ← Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le,
    ← Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le]
  exact_mod_cast key

/-- The shadows of `ℚ` (Ostrowski): every nontrivial absolute value on `ℚ` is the real one or the
`p`-adic one for a unique prime `p`. -/
theorem shadows (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    f ≈ Rat.AbsoluteValue.real ∨ ∃! p, ∃ (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p :=
  Rat.AbsoluteValue.equiv_real_or_padic f hf

/-- 道生一 as adjunction: an `ℝ`-algebra map out of `ℂ` is the same thing as a choice of a
square root of `-1`. -/
noncomputable def adjoinI (A : Type) [Ring A] [Algebra ℝ A] :
    {a : A // a * a = -1} ≃ (ℂ →ₐ[ℝ] A) := Complex.lift

/-- A posited unit arrives with a twin: `i ↦ -i` is the only other symmetry of `ℂ` over `ℝ`. -/
theorem twin (f : ℂ →ₐ[ℝ] ℂ) : f = AlgHom.id ℝ ℂ ∨ f = conjAe := real_algHom_eq_id_or_conj f

/-- A number located by order has no twin: the real line has no symmetry at all. -/
theorem no_twin_on_the_line (f : ℝ →+* ℝ) : f = RingHom.id ℝ := Subsingleton.elim _ _

/-- The price of the second axis: `ℂ` cannot be ordered compatibly with its arithmetic. -/
theorem no_order : ¬ ∃ _ : LinearOrder ℂ, IsStrictOrderedRing ℂ := by
  rintro ⟨_, _⟩
  have h : (0 : ℂ) ≤ I * I := mul_self_nonneg I
  rw [I_mul_I] at h
  exact absurd h (not_le.mpr neg_one_lt_zero)

end Dao42
