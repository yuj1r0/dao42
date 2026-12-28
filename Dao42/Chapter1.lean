module

/-!
# Chapter 1: one line, two punctuations

We know of no dispute about how the four lines of chapter 42 are punctuated, so in `Dao42` all
the freedom is in the modelling. The second line of chapter 1 needs a decision before any
modelling starts:

    無名天地之始有名萬物之母

* Reading A: 無，名天地之始；有，名萬物之母。
  "Non-being (無) names the beginning of heaven and earth; being (有) names the mother of all
  things."
* Reading B: 無名，天地之始；有名，萬物之母。
  "The nameless is the beginning of heaven and earth; the named is the mother of all things."

Both are attested in the commentaries. This file writes each one down and asks what can be said
about the pair. It imports nothing.

The two readings do not share a vocabulary. Reading A needs two objects, `wu` and `you`, and a
relation `Names`. Reading B needs one property, `Named`, and no object. Only the two things on the
right-hand sides, `beginning` and `mother`, are common (`Core`).

* `readingA_free`: reading A can be added to any core. It says nothing about `beginning` and
  `mother` themselves.
* `readingB_possible_iff`: reading B can be added exactly when `beginning ≠ mother`. It is the
  only one of the readings here that says something about the two things.
* `independent`: with both vocabularies side by side and nothing linking them, all four
  combinations of true and false occur.
* `plain_bridge_clash`: link them by "to be named is to have a name", and reading A refutes
  reading B. Calling the beginning 無 gives it a name.
* `wu_is_no_name_agree`: link them by "無 does not count as a name", and reading A gives reading B
  as long as nothing else names the beginning. `no_way_back` shows the converse fails.
* `readingB'_free`: reading B with 無名 and 有名 taken as two objects can be added to any core.

So whether the two punctuations agree, clash or have nothing to do with each other is settled by
the bridge, and the bridge is not in the text.

The statements here are one way of writing each reading. In a small pilot, five Claude models were
each given each punctuation once and asked for a first-order formula. Under A all five introduced
無 and 有 as constants and a naming predicate between them and the two things, which is `SigA`.
Under B none introduced 無. Two wrote 無名 and 有名 as predicates (`SigB` is the version with one
predicate and its negation) and three wrote them as constants (`SigB'`). This records where the
vocabularies come from. It is not evidence that they are the right ones.

No `sorry`. `#print axioms` reports no axioms for every theorem here except
`nameless_iff_only_wu`, which uses `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

namespace Dao1

/-! ## 1. The two vocabularies -/

/-- What both readings talk about. -/
structure Core where
  /-- The domain. -/
  Thing : Type
  /-- 天地之始, the beginning of heaven and earth. -/
  beginning : Thing
  /-- 萬物之母, the mother of all things. -/
  mother : Thing

/-- The vocabulary of reading A: two objects and a naming relation. -/
structure SigA extends Core where
  /-- 無 -/
  wu : Thing
  /-- 有 -/
  you : Thing
  /-- 名 as a verb: `Names n x` says that `n` names `x`. -/
  Names : Thing → Thing → Prop

/-- The vocabulary of reading B: one property. 無名 is its negation. -/
structure SigB extends Core where
  /-- 有名 -/
  Named : Thing → Prop

/-- 無，名天地之始；有，名萬物之母。 -/
abbrev ReadingA (M : SigA) : Prop := M.Names M.wu M.beginning ∧ M.Names M.you M.mother

/-- 無名，天地之始；有名，萬物之母。 -/
abbrev ReadingB (M : SigB) : Prop := ¬ M.Named M.beginning ∧ M.Named M.mother

/-! ## 2. What each reading says about the two things -/

/-- Reading A can be added to any core. -/
theorem readingA_free (C : Core) :
    ∃ (wu you : C.Thing) (Names : C.Thing → C.Thing → Prop),
      ReadingA { C with wu := wu, you := you, Names := Names } :=
  ⟨C.beginning, C.mother, fun _ _ => True, trivial, trivial⟩

/-- Reading A allows the beginning and the mother to be one thing with two names. -/
theorem readingA_allows_one :
    ∃ M : SigA, ReadingA M ∧ M.beginning = M.mother ∧ M.wu ≠ M.you :=
  ⟨{ Thing := Bool, beginning := false, mother := false, wu := false, you := true,
     Names := fun _ _ => True }, ⟨trivial, trivial⟩, rfl, Bool.false_ne_true⟩

/-- Reading B makes the beginning and the mother two things. -/
theorem readingB_separates (M : SigB) (h : ReadingB M) : M.beginning ≠ M.mother := by
  intro e
  apply h.1
  rw [e]
  exact h.2

/-- Reading B can be added to a core exactly when the beginning is not the mother. -/
theorem readingB_possible_iff (C : Core) :
    (∃ Named : C.Thing → Prop, ReadingB { C with Named := Named }) ↔ C.beginning ≠ C.mother := by
  constructor
  · rintro ⟨Named, h⟩
    exact readingB_separates { C with Named := Named } h
  · intro hne
    exact ⟨fun x => x = C.mother, hne, rfl⟩

/-! ## 3. Side by side, with no bridge -/

/-- Both vocabularies over one core. -/
structure Joint extends SigA where
  /-- 有名 -/
  Named : Thing → Prop

/-- The reading B part of a joint structure. -/
abbrev Joint.toSigB (M : Joint) : SigB := { M.toSigA.toCore with Named := M.Named }

/-- A model on two points: the beginning is `false` and is where `wu` sits, the mother is `true`
and is where `you` sits. -/
abbrev twoPoints (Names : Bool → Bool → Prop) (Named : Bool → Prop) : Joint :=
  { Thing := Bool, beginning := false, mother := true, wu := false, you := true,
    Names := Names, Named := Named }

/-- With nothing linking `Names` and `Named`, the two readings are independent. -/
theorem independent :
    (∃ M : Joint, ReadingA M.toSigA ∧ ReadingB M.toSigB) ∧
    (∃ M : Joint, ReadingA M.toSigA ∧ ¬ ReadingB M.toSigB) ∧
    (∃ M : Joint, ¬ ReadingA M.toSigA ∧ ReadingB M.toSigB) ∧
    (∃ M : Joint, ¬ ReadingA M.toSigA ∧ ¬ ReadingB M.toSigB) :=
  ⟨⟨twoPoints (fun _ _ => True) (fun x => x = true),
      ⟨trivial, trivial⟩, ⟨Bool.false_ne_true, rfl⟩⟩,
   ⟨twoPoints (fun _ _ => True) (fun _ => False),
      ⟨trivial, trivial⟩, fun h => h.2⟩,
   ⟨twoPoints (fun _ _ => False) (fun x => x = true),
      fun h => h.1, ⟨Bool.false_ne_true, rfl⟩⟩,
   ⟨twoPoints (fun _ _ => False) (fun _ => False),
      fun h => h.1, fun h => h.2⟩⟩

/-! ## 4. Two bridges -/

/-- The plain bridge: to be named is to have something that names you. -/
def PlainBridge (M : Joint) : Prop := ∀ x, M.Named x ↔ ∃ n, M.Names n x

/-- The other bridge: 無 does not count as a name. -/
def WuIsNoName (M : Joint) : Prop := ∀ x, M.Named x ↔ ∃ n, n ≠ M.wu ∧ M.Names n x

/-- Under the plain bridge, reading A refutes reading B: calling the beginning 無 names it. -/
theorem plain_bridge_clash (M : Joint) (hb : PlainBridge M) (hA : ReadingA M.toSigA) :
    ¬ ReadingB M.toSigB :=
  fun hB => hB.1 ((hb M.beginning).2 ⟨M.wu, hA.1⟩)

/-- The plain bridge and reading A can hold together, so `plain_bridge_clash` is not empty. -/
theorem plain_bridge_possible : ∃ M : Joint, PlainBridge M ∧ ReadingA M.toSigA :=
  ⟨twoPoints (fun _ _ => True) (fun _ => True),
    fun _ => ⟨fun _ => ⟨true, trivial⟩, fun _ => trivial⟩, trivial, trivial⟩

/-- If 無 is no name, "the beginning is nameless" says that nothing but 無 names it. -/
theorem nameless_iff_only_wu (M : Joint) (hb : WuIsNoName M) :
    ¬ M.Named M.beginning ↔ ∀ n, M.Names n M.beginning → n = M.wu := by
  constructor
  · intro hnn n hn
    exact Classical.byContradiction fun hne => hnn ((hb M.beginning).2 ⟨n, hne, hn⟩)
  · intro honly h
    obtain ⟨n, hne, hn⟩ := (hb M.beginning).1 h
    exact hne (honly n hn)

/-- If 無 is no name, nothing else names the beginning, and 有 is not 無, then reading A gives
reading B. -/
theorem wu_is_no_name_agree (M : Joint) (hb : WuIsNoName M)
    (honly : ∀ n, M.Names n M.beginning → n = M.wu) (hne : M.you ≠ M.wu)
    (hA : ReadingA M.toSigA) : ReadingB M.toSigB := by
  refine ⟨?_, (hb M.mother).2 ⟨M.you, hne, hA.2⟩⟩
  intro h
  obtain ⟨n, hn, hnames⟩ := (hb M.beginning).1 h
  exact hn (honly n hnames)

/-- The hypotheses of `wu_is_no_name_agree` can hold together. -/
theorem wu_is_no_name_possible :
    ∃ M : Joint, WuIsNoName M ∧ (∀ n, M.Names n M.beginning → n = M.wu) ∧ M.you ≠ M.wu ∧
      ReadingA M.toSigA ∧ ReadingB M.toSigB := by
  refine ⟨twoPoints (fun n x => n = x) (fun x => x = true), ?_, fun n h => h, by decide,
    ⟨rfl, rfl⟩, ⟨Bool.false_ne_true, rfl⟩⟩
  intro x
  constructor
  · intro hx
    exact ⟨true, by decide, hx.symm⟩
  · rintro ⟨n, hn, rfl⟩
    cases n
    · exact absurd rfl hn
    · rfl

/-- There is no way back: under the same bridge reading B can hold while 無 names nothing. -/
theorem no_way_back :
    ∃ M : Joint, WuIsNoName M ∧ ReadingB M.toSigB ∧ ¬ ReadingA M.toSigA := by
  refine ⟨twoPoints (fun n x => n = true ∧ x = true) (fun x => x = true), ?_,
    ⟨Bool.false_ne_true, rfl⟩, fun h => Bool.false_ne_true h.1.1⟩
  intro x
  constructor
  · intro hx
    exact ⟨true, by decide, rfl, hx⟩
  · rintro ⟨_, _, _, hx⟩
    exact hx

/-! ## 5. Reading B with two objects -/

/-- Reading B as three of the five models wrote it: 無名 and 有名 are two objects. -/
structure SigB' extends Core where
  /-- 無名 -/
  theNameless : Thing
  /-- 有名 -/
  theNamed : Thing

/-- 無名，天地之始；有名，萬物之母。 with 無名 and 有名 as objects. -/
abbrev ReadingB' (M : SigB') : Prop := M.theNameless = M.beginning ∧ M.theNamed = M.mother

/-- This version can be added to any core. Until something links `theNameless` to namelessness, it
says nothing. -/
theorem readingB'_free (C : Core) :
    ∃ a b : C.Thing, ReadingB' { C with theNameless := a, theNamed := b } :=
  ⟨C.beginning, C.mother, rfl, rfl⟩

end Dao1
