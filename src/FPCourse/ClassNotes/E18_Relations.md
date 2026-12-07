```lean
import Mathlib.Data.Set.Image

namespace E18
```

# Relations

In [Sets](./E17_Sets.md), membership was a proposition about one element.
Relations use a proposition about two or more elements.

In traditional mathematics, a relation on a sequence of sets, `S1, S2, ...,
Sn`, is a set of tuples from the product set, `S1 × S2 × ... × Sn`. Under
this definition, a relation on just one set is a set of 1-tuples, one for
each element of the set. This tuple set is isomorphic to the original set,
and mathematicians are generally satisfied to ignore this distinction as a
technicality.

In the type theory of Lean and related proof assistants, we generally
represent a set as a (membership) predicate on the values of one member
type. We now generalize to n-ary relations, representing them as predicates
with n type parameters.

A particularly important case is where `n = 2`. We call such relations
*binary* relations. If the two types are distinct, we obtain *heterogeneous*
relations; and if the same, *homogeneous*. The homogeneous case is an
especially important case, as such relations are *composable*.

A binary relation between types `α` and `β` is thus a predicate on pairs:

```lean
abbrev Rel (α β : Type*) := α → β → Prop
```

A term `r : Rel α β` applied to `a : α` and `b : β` gives a proposition
`r a b`: the claim that `a` and `b` are related. Viewed through the tuple
definition above, `r` is equally a set of pairs, `Set (α × β)`, tested by
applying `r` to the components of a pair `(a, b)`.

Finally, the major emphasis in this chapter is on the formal definition of
properties of relations, of binary relations more specifically, and of
homogeneous binary relations in particular. You have already learned that
such a relation can have the property of being single valued. Such a
relation then represents a function, for which, given a first "input"
argument, `a`, there is never more than one distinct second element, `b`,
with the pair satisfying the membership predicate.
```lean
-- A binary relation is a curried predicate.
abbrev Rel (α β : Type*) := α → β → Prop

-- Example relations:
def divides : Rel Nat Nat := fun m n => ∃ k, n = m * k
def sameLength : Rel (List α) (List β) := fun xs ys => xs.length = ys.length
abbrev  lePair : Rel Nat Nat := (· ≤ ·)

example : lePair 2 3 := by decide

-- Membership in a relation:
example : divides 3 12 := ⟨4, rfl⟩
example : divides 1 n := ⟨n, (Nat.one_mul n).symm⟩   -- for any n
```

> **Checkpoint — `divides`.** `divides m n` is `∃ k, n = m * k`; the example above
> witnesses `divides 3 12` with `k = 4`. **Predict** whether that witness equation holds,
> then check.
```lean
#eval decide (12 = 3 * 4)   -- predict first (the witness for divides 3 12)
```

> **Checkpoint — `sameLength`.** `sameLength xs ys` unfolds to `xs.length = ys.length`.
> **Predict** whether a 3-element list and a 3-element list are related, then check.
```lean
#eval decide ([1, 2, 3].length = ['a', 'b', 'c'].length)   -- predict first (sameLength unfolded)
```

> **Checkpoint — `lePair`.** `lePair` is `(· ≤ ·)` packaged as a `Rel Nat Nat`. **Predict**
> whether `3` and `5` are related, then check (using `≤` directly).
```lean
#eval decide ((3 : Nat) ≤ 5)   -- predict first (lePair 3 5)
```

## Properties of relations

Key relational properties are propositions.  We state each as a type
so that checking a relation has the property means inhabiting the type.
```lean
-- Reflexive: every element is related to itself
def RelReflexive (r : Rel α α) : Prop := ∀ a, r a a

-- Symmetric: if a is related to b then b is related to a
def RelSymmetric (r : Rel α α) : Prop := ∀ a b, r a b → r b a

-- Antisymmetric: if a is related to b and b is related to a, they're equal
def RelAntisymmetric (r : Rel α α) : Prop := ∀ a b, r a b → r b a → a = b

-- Asymmetric: if a is related to b, then b is never related to a
def RelAsymmetric (r : Rel α α) : Prop := ∀ a b, r a b → ¬ r b a

-- Transitive: r a b and r b c implies r a c
def RelTransitive (r : Rel α α) : Prop := ∀ a b c, r a b → r b c → r a c

-- An equivalence relation satisfies reflexivity, symmetry, and transitivity:
def Equivalence' (r : Rel α α) : Prop :=
  RelReflexive r ∧ RelSymmetric r ∧ RelTransitive r

-- ≤ on Nat is reflexive and transitive but not symmetric. Rather than just
-- citing Nat.le_refl and Nat.le_trans, these proofs build the witnesses
-- directly: Nat.le is itself an inductive type with constructors `refl` and
-- `step`, so reflexivity is just the constructor, and transitivity recurses
-- on the proof that b ≤ c, exactly as Nat.le_trans does internally.
example : RelReflexive (· ≤ · : Rel Nat Nat) :=
  fun _ => Nat.le.refl

example : RelTransitive (· ≤ · : Rel Nat Nat) :=
  fun a _ _ hab hbc =>
    hbc.rec (motive := fun c _ => a ≤ c) hab (fun _ ih => ih.step)

example : ¬ RelSymmetric (· ≤ · : Rel Nat Nat) :=
  fun h => absurd (h 0 1 (Nat.zero_le 1)) (by decide)

-- ≤ on Nat is antisymmetric: a ≤ b and b ≤ a forces a = b
example : RelAntisymmetric (· ≤ · : Rel Nat Nat) :=
  fun _ _ => Nat.le_antisymm

-- < on Nat is asymmetric: a < b rules out b < a
example : RelAsymmetric (· < · : Rel Nat Nat) :=
  fun _ _ => Nat.lt_asymm

-- = on Nat is an equivalence relation:
example : Equivalence' (· = · : Rel Nat Nat) :=
  ⟨fun _ => rfl,
   fun _ _ h => h.symm,
   fun _ _ _ h1 h2 => h1.trans h2⟩
```

> **Checkpoint — reflexivity.** `RelReflexive r` is `∀ a, r a a`. For `≤` on `Nat`,
> Lean can decide each concrete instance. **Predict** whether `3 ≤ 3` holds, then check.
```lean
#eval decide ((3 : Nat) ≤ 3)   -- predict first
```

> **Checkpoint — symmetry fails for `≤`.** Symmetry would need `r a b → r b a` for *all*
> `a, b`. **Predict** the witness that breaks it — `0 ≤ 1` holds but `1 ≤ 0` does not —
> then check.
```lean
#eval decide ((0 : Nat) ≤ 1 ∧ ¬ ((1 : Nat) ≤ 0))   -- predict first (a counterexample to symmetry)
```

> **Checkpoint — transitivity.** `RelTransitive r` needs `r a b → r b c → r a c`. **Predict**
> this instance chaining `1 ≤ 2` and `2 ≤ 3`, then check.
```lean
#eval decide (((1 : Nat) ≤ 2) → ((2 : Nat) ≤ 3) → ((1 : Nat) ≤ 3))   -- predict first
```

> **Checkpoint — equivalence (`=`).** `=` on `Nat` is reflexive, symmetric, and transitive.
> **Predict** this bundle — `2 = 2` and (`2 = 3 → 3 = 2`) — then check.
```lean
#eval decide ((2 : Nat) = 2 ∧ ((2 : Nat) = 3 → (3 : Nat) = 2))   -- predict first
```

## Orders

A homogeneous relation that is reflexive, antisymmetric, and transitive is
called a *partial order* — "partial" because two elements need not be
comparable at all. If, in addition, *every* pair of elements is comparable
(one relates to the other, possibly both when they're equal), the order is
*total* (also called *linear*). `≤` on `Nat` is total: any two natural
numbers are comparable. Divisibility, `∣`, on `Nat` is only partial: `2`
and `3` are each unrelated to the other.
```lean
def RelPartialOrder (r : Rel α α) : Prop :=
  RelReflexive r ∧ RelAntisymmetric r ∧ RelTransitive r

def RelTotalOrder (r : Rel α α) : Prop :=
  RelPartialOrder r ∧ ∀ a b, r a b ∨ r b a

-- ≤ on Nat is a partial order, and in fact total:
example : RelPartialOrder (· ≤ · : Rel Nat Nat) :=
  ⟨fun _ => Nat.le.refl,
   fun _ _ => Nat.le_antisymm,
   fun a _ _ hab hbc => hbc.rec (motive := fun c _ => a ≤ c) hab (fun _ ih => ih.step)⟩

example : RelTotalOrder (· ≤ · : Rel Nat Nat) :=
  ⟨⟨fun _ => Nat.le.refl,
    fun _ _ => Nat.le_antisymm,
    fun a _ _ hab hbc => hbc.rec (motive := fun c _ => a ≤ c) hab (fun _ ih => ih.step)⟩,
   Nat.le_total⟩

-- ∣ on Nat is a partial order but not total: 2 and 3 are incomparable
example : ¬ RelTotalOrder (· ∣ · : Rel Nat Nat) :=
  fun ⟨_, htotal⟩ =>
    (htotal 2 3).elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
```

> **Checkpoint — totality.** `RelTotalOrder r` adds `∀ a b, r a b ∨ r b a` to a partial
> order. **Predict** whether `2 ∣ 3` or `3 ∣ 2` holds — neither should — then check.
```lean
#eval decide (¬ ((2 : Nat) ∣ 3) ∧ ¬ ((3 : Nat) ∣ 2))   -- predict first (⇒ ∣ is not total)
```

A *well-founded* order has no infinite strictly descending chain
`a0, a1, a2, ...` with `a0` "above" `a1` "above" `a2`, and so on forever.
Equivalently (and this is how Lean's library states it), every element is
*accessible*: reachable by only finitely many descending steps from
"below." `<` on `Nat` is well-founded — you cannot step down from a natural
number forever, since `0` has nothing below it. `<` on `Int`, by contrast,
is *not* well-founded: `0 > -1 > -2 > ...` descends forever.

Well-foundedness is exactly the property that makes recursion well-defined.
When you write a recursive function, Lean must rule out the possibility
that it unfolds forever on some input — a definition that compiles but never
finishes would make every type inhabited (from `False`, trivially) and
collapse the logic. Lean's termination checker works by finding a
*measure*: a function from the argument(s) to some type equipped with a
well-founded relation (`Nat` and `<` by default), together with a proof
that the measure strictly decreases on every recursive call. Structural
recursion (recursing on a smaller constructor argument, as with `List` or
`Nat`) is just the common case where this measure and its well-foundedness
proof are inferred automatically; `termination_by` and `decreasing_by` let
you supply them yourself when the recursion is not structural. Either way,
the well-founded relation is *why* the recursive call is on strictly
smaller input than the one you started with, so the chain of calls cannot
descend forever and must reach a base case.
```lean
def RelWellFounded (r : Rel α α) : Prop := WellFounded r

-- < on Nat is well-founded: this is exactly what licenses recursion that
-- decreases a Nat-valued measure, e.g. structural recursion on Nat itself.
example : RelWellFounded (· < · : Rel Nat Nat) := Nat.lt_wfRel.wf
```

## Relational composition and image

*Composition* of relations: following `r` and then `s` relates `a` to `c`
if there exists a bridge `b` such that `r a b` and `s b c`.

The *image* of a set under a function `f` is the set of outputs reachable by applying
`f` to its elements. This is also the relational image for the graph relation
`fun a b => f a = b` induced by `f`.
```lean
-- Relational composition:
def relComp (r : Rel α β) (s : Rel β γ) : Rel α γ :=
  fun a c => ∃ b, r a b ∧ s b c
```

> **Checkpoint — relational composition.** `relComp (· ≤ ·) (· ≤ ·) 1 3` is
> `∃ b, 1 ≤ b ∧ b ≤ 3`.
> A *witness* establishes the existential claim. **Predict** whether `b = 2` works by checking
> `1 ≤ 2 ∧ 2 ≤ 3`.
```lean
#eval decide (((1 : Nat) ≤ 2) ∧ ((2 : Nat) ≤ 3))   -- predict first (b = 2 witnesses relComp)

-- Image of a set under a function (as a relation):
#check @Set.image
-- Set.image : (α → β) → Set α → Set β
-- (Set.image f s) b ↔ ∃ a ∈ s, f a = b

-- Preimage:
#check @Set.preimage
-- Set.preimage : (α → β) → Set β → Set α
-- (Set.preimage f t) a ↔ f a ∈ t

-- Image of the universal set is the range:
theorem image_univ (f : α → β) :
    Set.image f Set.univ = Set.range f :=
  Set.image_univ
```

> **Checkpoint — image / range.** `b ∈ Set.image f s` means `∃ a ∈ s, f a = b`, and
> `image f univ = range f`. A witness `a` settles one such membership. **Predict** whether
> `6` lies in the image of `(· * 2)` because `3 ↦ 6`, i.e. that `(· * 2) 3 = 6`, then check.
```lean
#eval decide ((fun (x : Nat) => x * 2) 3 = 6)   -- predict first (3 ↦ 6, so 6 ∈ image)
```

## Functions as total relations

A function `f : α → β` determines a *total functional relation*, the set of
pairs `{(a, f a) | a : α}`. A relation is *functional* when each input is related
to at most one output, and *total* when each input is related to at least one
output. Together these properties give exactly one output per input.

Sets and relations are the language in which we write specifications for
programs dealing with collections of data.  The Dict type class (Week 11)
is a partial function — a relation where each key relates to at most one
value.  Sorting is about relations between the input and output lists.
> **Checkpoint — functional relation.** A function `f` induces the relation
> `fun a b => f a = b`, in which each input relates to *exactly one* output. **Predict**
> whether `2` relates to `4` under `(· * 2)`, i.e. that `(· * 2) 2 = 4`, then check.
```lean
#eval decide ((fun (x : Nat) => x * 2) 2 = 4)   -- predict first
```

## Exercises

Each exercise carries a banner — `[id] · competency · tier · level · target` — and,
where it asks you to build something, an **acceptance check**: paste it beneath your
definition in your own file and it must succeed.  `#guard` is silent on success and
errors on failure, so the compiler is your grader.  See `EXERCISE_CONVENTIONS.md` for
the schema.  Do every **core** exercise; **stretch** exercises go deeper and are
optional.

---

**[E18.1]** · *counterexample finding* · tier 1 · **core**

A student claims *"`divides` is symmetric: if `m` divides `n` then `n` divides `m`."*  It
is **wrong**.  On `Nat`, `divides m n` (`∃ k, n = m * k`, defined above) is exactly `m ∣ n`.  Find a
witness where one direction holds and the other fails, and encode it as the fact that
**must hold**, so the check **succeeds**:

```lean
#guard decide ((3 : Nat) ∣ 12 ∧ ¬ ((12 : Nat) ∣ 3)) = true
#guard decide (¬ ((2 : Nat) ∣ 3)) = true
```

Which single property of `≤` also fails, with the *same shape* of witness?

---

**[E18.2]** · *type-directed derivation* · tier 2 · **core** · target `converseB`

Derive `converseB : (α → β → Bool) → (β → α → Bool)`, the *converse* of a Boolean relation
— swap the two arguments, as in the definition of symmetry above.  Produce a
**derivation trace** in the Week 2 §2.6 format — the trace is the graded artifact — then
the `def`.  *First-step hint:* the result type is `β → α → Bool`, so introduce the relation
`r`, then `b : β`, then `a : α`; only `r a b` type-checks as the body.  Effort: ~3 trace
steps, 1 line of code.

```lean
#guard converseB (fun a b => decide (a ≤ b)) 5 3 = true    -- swaps to decide (3 ≤ 5)
#guard converseB (fun a b => decide (a ≤ b)) 3 5 = false   -- swaps to decide (5 ≤ 3)
#guard converseB (fun a b => a == b) 2 (2 : Nat) = true
```

---

**[E18.3]** · *specification writing + decidability identification* · tier 1 · **stretch** · target `IsOrder`

State, as a `Prop`, what it means for `r : Rel Nat Nat` to be an *order*: reflexive,
transitive, and **antisymmetric** (`∀ a b, r a b → r b a → a = b`).  Do not prove the
general claim for `≤`; instead confirm each of the three clauses on concrete `Nat`
instances — antisymmetry holds *vacuously* when the two `≤`s cannot both point the
same way:

```lean
-- def IsOrder (r : Rel Nat Nat) : Prop :=
--   (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧ (∀ a b, r a b → r b a → a = b)
#guard decide ((3 : Nat) ≤ 3) = true                                         -- reflexive instance
#guard decide (((1 : Nat) ≤ 2) → ((2 : Nat) ≤ 5) → ((1 : Nat) ≤ 5)) = true   -- transitive instance
#guard decide (((2 : Nat) ≤ 3) → ((3 : Nat) ≤ 2) → (2 : Nat) = 3) = true     -- antisymmetric instance
```

Why is the general `IsOrder (· ≤ ·)` statement itself **not** `decide`-checkable?

---

**[E18.4]** · *type reading (free theorems)* · tier 2 · **stretch**

Look at the type of `relComp`, namely `Rel α β → Rel β γ → Rel α γ`, polymorphic
in `α`, `β`, `γ`. Why does the definition quantify over a bridging `b : β`?
What would the composition mean if `β` were empty? Give a different definition
with the same type to show that the type alone does not require composition.
This echoes the free theorems of Week 7 (§7.2). No code to submit.

---

**[E18.5]** · *specification writing + decidability identification* · tier 1 · **stretch** · target `IsPrefix`

Define the relation `IsPrefix : Rel (List α) (List α)` — `xs` is a prefix of `ys` when some
`zs` extends it:

```lean
def IsPrefix (xs ys : List α) : Prop := ∃ zs, xs ++ zs = ys
```

Using the relation properties above (`RelReflexive` and `RelTransitive`), state — do not prove — that
`IsPrefix` is reflexive and transitive.  *Hint for reflexivity:* which `zs` witnesses
`xs ++ zs = xs`?  The bare `∃ zs` ranges over an unbounded domain, so `decide` cannot close
it; check instances through the decidable Boolean `List.isPrefixOf` instead, and say in one
line why that one computes while the `∃` does not:

```lean
#guard ([1, 2] : List Nat).isPrefixOf [1, 2, 3]
#guard ([] : List Nat).isPrefixOf [1, 2, 3]
#guard ([1, 2, 3] : List Nat).isPrefixOf [1, 2, 3]   -- reflexivity, on an instance
#guard !(([2, 3] : List Nat).isPrefixOf [1, 2, 3])
```

---

**[E18.6]** · *specification reading + counterexample finding* · tier 3 (reading) +
tier 1 · **stretch**

State the specification *"the image of `s ∩ t` under `f` is a subset of
`Set.image f s ∩ Set.image f t`."*  This is Mathlib's `Set.image_inter_subset`, whose type is
`f '' (s ∩ t) ⊆ f '' s ∩ f '' t` — look it up and read it.  Then explain in two or three
sentences why this is only a **subset** and not an equality, exhibit concrete `f`, `s`, `t`
over `Nat` for which the two sides genuinely differ, and name the property of `f` that would
buy you the reverse inclusion.  No code to submit.

```lean
end E18
```


<div class="issue-box">📝 <a href="https://github.com/kevinsullivan/Lean4CS1/issues/new">Report an issue</a> with this section</div>

