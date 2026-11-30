```lean
import Mathlib.Order.BooleanAlgebra.Set
```

# Sets: Library Proof Supplement

From "Intersection is `∧`" onward, `E17_Sets.lean` cites a Mathlib lemma
after each "from scratch" proof, under the comment `-- Lean's library has
the same fact ready-made:`. This supplement collects those citations, in
the order they appear, and for each gives the proposition it proves and a
from-scratch proof of that same proposition twice — first as a term, then
as a tactic script. Every proof below is checked by the Lean compiler, the
same as every other page in this book.

---

### `Set.mem_inter_iff`

`s ∩ t`'s membership predicate is *defined* to be `fun x => s x ∧ t x`, so
this `↔` already holds before any reasoning starts — proving it is just
unfolding `∩`.

```lean
x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t
```

**Term mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s ∩ t ↔ x ∈ s ∧ x ∈ t := by
  rfl  -- ∩'s membership predicate unfolds to ∧ by definition, so both sides already match
```

---

### `Set.mem_union`

`s ∪ t`'s membership predicate is *defined* to be `fun x => s x ∨ t x`, so
— same as `∩` — there's nothing to split into directions; unfolding `∪`
settles it outright.

```lean
x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t
```

**Term mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := by
  rfl  -- ∪'s membership predicate unfolds to ∨ by definition, so both sides already match
```

---

### `Set.mem_compl_iff`

`sᶜ`'s membership predicate is *defined* to be `fun x => ¬ s x` — the
complement swaps membership for its negation by definition, not by any
argument.

```lean
x ∈ sᶜ ↔ ¬ x ∈ s
```

**Term mode:**
```lean
example (x : α) (s : Set α) : x ∈ sᶜ ↔ ¬ x ∈ s :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (x : α) (s : Set α) : x ∈ sᶜ ↔ ¬ x ∈ s := by
  rfl  -- ᶜ's membership predicate unfolds to ¬ by definition, so both sides already match
```

---

### `Set.mem_sdiff`

`s \ t`'s membership predicate is *defined* to be `fun x => s x ∧ ¬ t x` —
belonging to the difference just *is* belonging to `s` while failing to
belong to `t`.

```lean
x ∈ s \ t ↔ x ∈ s ∧ ¬ x ∈ t
```

**Term mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s \ t ↔ x ∈ s ∧ ¬ x ∈ t :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (x : α) (s t : Set α) : x ∈ s \ t ↔ x ∈ s ∧ ¬ x ∈ t := by
  rfl  -- \'s membership predicate unfolds to ∧ ¬ by definition, so both sides already match
```

---

### `Set.ssubset_iff_subset_ne`

Unlike the four set-builder operations above, `⊂` is *not* definitional —
`⊆` alone carries no `≠` — so both directions of this `↔` do real work,
turning on antisymmetry of `⊆`: `s ⊆ t` together with `t ⊆ s` forces
`s = t`.

```lean
s ⊂ t ↔ s ⊆ t ∧ s ≠ t
```

**Term mode:**
```lean
example (s t : Set α) : s ⊂ t ↔ s ⊆ t ∧ s ≠ t :=
  Iff.intro
    -- h : s ⊂ t unfolds to h.1 : s ⊆ t and h.2 : ¬ (t ⊆ s). To get s ≠ t,
    -- assume heq : s = t and derive False from h.2.
    (fun h => ⟨h.1, fun heq =>
      -- `heq ▸ e`, for `heq : a = b`, rewrites occurrences of `a` to `b` in
      -- the *type* of `e`, choosing which occurrences by unifying against
      -- the type the call site expects. Here `e := (fun _ hx => hx : s ⊆ s)`
      -- and `h.2` expects a proof of `t ⊆ s`, so `heq ▸ e` rewrites only the
      -- left `s` of `s ⊆ s` to `t`, producing exactly `t ⊆ s`.
      h.2 (heq ▸ (fun _ hx => hx : s ⊆ s))⟩)
    (fun ⟨hsub, hne⟩ => ⟨hsub, fun hts => hne (
      -- funext : (∀ x, f x = g x) → f = g. Sets are functions to Prop, so
      -- this is the only way to produce the equality `s = t` the outer `hne`
      -- needs, from an argument that holds pointwise, at each `x`.
      funext fun _ =>
        -- propext : (P ↔ Q) → P = Q. At this `x`, `hsub`/`hts` give both
        -- directions of `x ∈ s ↔ x ∈ t`; propext turns that `↔` into the
        -- `Prop` equality `funext` needs at this one point.
        propext (Iff.intro (fun hx => hsub hx) (fun hx => hts hx)))⟩)
```

**Tactic mode:**
```lean
example (s t : Set α) : s ⊂ t ↔ s ⊆ t ∧ s ≠ t := by
  constructor                                 -- split the ↔ into its two directions
  · intro h                                   -- forward: assume h : s ⊂ t
    refine ⟨h.1, fun heq => h.2 ?_⟩            -- h.1 gives s ⊆ t directly; for s ≠ t, assume heq : s = t and leave a goal of t ⊆ s
    rw [heq]                                  -- rewrite the goal t ⊆ s to t ⊆ t using heq, closed automatically since ⊆ is reflexive
  · intro ⟨hsub, hne⟩                         -- backward: assume hsub : s ⊆ t and hne : s ≠ t
    refine ⟨hsub, fun hts => hne ?_⟩          -- hsub gives s ⊆ t directly; for ¬(t ⊆ s), assume hts : t ⊆ s and leave a goal of s = t
    apply Set.Subset.antisymm hsub hts        -- s ⊆ t and t ⊆ s together force s = t, by antisymmetry of ⊆
```

---

### `Set.ext_iff`

Set equality is literal function equality (`s = t` as functions
`α → Prop`), which is almost never how you *establish* an equality in
practice. This lemma gives the usable, pointwise reformulation: two sets
are equal iff they agree, element by element, on membership.

```lean
s = t ↔ ∀ x, x ∈ s ↔ x ∈ t
```

**Term mode:**
```lean
example (s t : Set α) : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t :=
  Iff.intro (fun h _x => h ▸ Iff.rfl) (fun h => funext fun x => propext (h x))
```

**Tactic mode:**
```lean
example (s t : Set α) : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t := by
  constructor               -- split the ↔ into its two directions
  · intro h x                -- forward: assume h : s = t and an arbitrary x
    rw [h]                   -- rewrite x ∈ s to x ∈ t using h, leaving x ∈ t ↔ x ∈ t, closed by Iff.rfl
  · intro h                  -- backward: assume h : ∀ x, x ∈ s ↔ x ∈ t
    ext x                    -- reduce the goal s = t to x ∈ s ↔ x ∈ t, for an arbitrary x
    exact h x                -- h applied at this x is exactly that goal
```

---

### `Set.mem_prod`

`s ×ˢ t`'s membership predicate acts on a *pair* `p : α × β`, defined
componentwise: `p` belongs iff its first component belongs to `s` and its
second belongs to `t`. Still just unfolding a definition.

```lean
p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t
```

**Term mode:**
```lean
example (s : Set α) (t : Set β) (p : α × β) : p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (s : Set α) (t : Set β) (p : α × β) : p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  rfl  -- ×ˢ's membership predicate unfolds to ∧ on the two components, by definition
```

---

### `Set.mem_powerset_iff`

`𝒫 s`'s elements are themselves sets: `x : Set α` belongs to the powerset
of `s` iff `x ⊆ s`, by definition — the powerset operation doesn't add
anything beyond restating `⊆` as a membership predicate on sets.

```lean
x ∈ 𝒫 s ↔ x ⊆ s
```

**Term mode:**
```lean
example (s x : Set α) : x ∈ 𝒫 s ↔ x ⊆ s :=
  Iff.rfl
```

**Tactic mode:**
```lean
example (s x : Set α) : x ∈ 𝒫 s ↔ x ⊆ s := by
  rfl  -- 𝒫's membership predicate unfolds to ⊆ by definition, so both sides already match
```

---

### `Set.inter_comm`

`∩` commutes because `∧` does: swapping `s` and `t` inside the membership
predicate is just swapping the two sides of an `∧`, pointwise, at every
`x`.

```lean
s ∩ t = t ∩ s
```

**Term mode:**
```lean
example (s t : Set α) : s ∩ t = t ∩ s :=
  funext fun _ => propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
```

**Tactic mode:**
```lean
example (s t : Set α) : s ∩ t = t ∩ s := by
  ext x                      -- reduce s ∩ t = t ∩ s to x ∈ s ∩ t ↔ x ∈ t ∩ s, for an arbitrary x
  constructor                -- split that ↔ into its two directions
  · intro h                   -- forward: h : x ∈ s ∩ t, i.e. h : x ∈ s ∧ x ∈ t
    exact ⟨h.2, h.1⟩           -- swap the two conjuncts to get x ∈ t ∧ x ∈ s
  · intro h                   -- backward: h : x ∈ t ∩ s, i.e. h : x ∈ t ∧ x ∈ s
    exact ⟨h.2, h.1⟩           -- swap back to get x ∈ s ∧ x ∈ t
```

`ext x` is the tactic counterpart of `funext` + `propext` together: it
reduces a set equality to an `↔` of memberships at an arbitrary `x`.

---

### `Set.union_comm`

`∪` commutes because `∨` does: swapping `s` and `t` swaps the two
disjuncts of `s x ∨ t x`, pointwise, at every `x`.

```lean
s ∪ t = t ∪ s
```

**Term mode:**
```lean
example (s t : Set α) : s ∪ t = t ∪ s :=
  funext fun _ => propext (Iff.intro
    (fun h => match h with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
    (fun h => match h with | Or.inl a => Or.inr a | Or.inr b => Or.inl b))
```

**Tactic mode:**
```lean
example (s t : Set α) : s ∪ t = t ∪ s := by
  ext x                      -- reduce s ∪ t = t ∪ s to x ∈ s ∪ t ↔ x ∈ t ∪ s, for an arbitrary x
  constructor                -- split that ↔ into its two directions
  · intro h                   -- forward: h : x ∈ s ∪ t, i.e. h : x ∈ s ∨ x ∈ t
    rcases h with a | b        -- case on which disjunct holds: a : x ∈ s, or b : x ∈ t
    · exact Or.inr a            -- a : x ∈ s proves the right disjunct of the goal x ∈ t ∨ x ∈ s
    · exact Or.inl b            -- b : x ∈ t proves the left disjunct of the goal x ∈ t ∨ x ∈ s
  · intro h                   -- backward: h : x ∈ t ∪ s, i.e. h : x ∈ t ∨ x ∈ s
    rcases h with a | b        -- case on which disjunct holds: a : x ∈ t, or b : x ∈ s
    · exact Or.inr a            -- a : x ∈ t proves the right disjunct of the goal x ∈ s ∨ x ∈ t
    · exact Or.inl b            -- b : x ∈ s proves the left disjunct of the goal x ∈ s ∨ x ∈ t
```

---

### `Set.inter_union_distrib_left`

This is the `∧`-over-`∨` distributive law, lifted pointwise to sets:
`r x ∧ (s x ∨ t x) ↔ (r x ∧ s x) ∨ (r x ∧ t x)`, read off a membership
predicate at a time.

```lean
r ∩ (s ∪ t) = (r ∩ s) ∪ (r ∩ t)
```

**Term mode:**
```lean
example (r s t : Set α) : r ∩ (s ∪ t) = (r ∩ s) ∪ (r ∩ t) :=
  funext fun _ => propext
    (Iff.intro
      (fun ⟨hr, hst⟩ => match hst with
        | Or.inl hs => Or.inl ⟨hr, hs⟩
        | Or.inr ht => Or.inr ⟨hr, ht⟩)
      (fun h => match h with
        | Or.inl ⟨hr, hs⟩ => ⟨hr, Or.inl hs⟩
        | Or.inr ⟨hr, ht⟩ => ⟨hr, Or.inr ht⟩))
```

**Tactic mode:**
```lean
example (r s t : Set α) : r ∩ (s ∪ t) = (r ∩ s) ∪ (r ∩ t) := by
  ext x                               -- reduce the set equality to x ∈ r ∩ (s ∪ t) ↔ x ∈ (r ∩ s) ∪ (r ∩ t)
  constructor                         -- split that ↔ into its two directions
  · intro ⟨hr, hst⟩                    -- forward: destructure x ∈ r ∩ (s ∪ t) into hr : x ∈ r and hst : x ∈ s ∨ x ∈ t
    rcases hst with hs | ht             -- case on which side of hst holds
    · exact Or.inl ⟨hr, hs⟩              -- hr, hs give x ∈ r ∩ s, the left disjunct of the goal
    · exact Or.inr ⟨hr, ht⟩              -- hr, ht give x ∈ r ∩ t, the right disjunct of the goal
  · intro h                           -- backward: h : x ∈ (r ∩ s) ∪ (r ∩ t)
    rcases h with ⟨hr, hs⟩ | ⟨hr, ht⟩    -- case on which disjunct holds, destructuring its ∧ immediately
    · exact ⟨hr, Or.inl hs⟩              -- hr : x ∈ r, and hs gives the left disjunct of s ∪ t
    · exact ⟨hr, Or.inr ht⟩              -- hr : x ∈ r, and ht gives the right disjunct of s ∪ t
```

---

### `Set.compl_union`

This is De Morgan's law, `¬(P ∨ Q) ↔ ¬P ∧ ¬Q`, lifted pointwise to sets:
being outside a union means being outside both sets at once.

```lean
(s ∪ t)ᶜ = sᶜ ∩ tᶜ
```

**Term mode:**
```lean
example (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ :=
  funext fun _ => propext
    (Iff.intro
      (fun h => ⟨fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩)
      (fun h hst => match hst with
        | Or.inl hs => h.1 hs
        | Or.inr ht => h.2 ht))
```

**Tactic mode:**
```lean
example (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := by
  ext x                       -- reduce the set equality to x ∈ (s ∪ t)ᶜ ↔ x ∈ sᶜ ∩ tᶜ
  constructor                 -- split that ↔ into its two directions
  · intro h                    -- forward: h : x ∈ (s ∪ t)ᶜ, i.e. h : ¬(x ∈ s ∨ x ∈ t)
    exact ⟨fun hs => h (Or.inl hs), fun ht => h (Or.inr ht)⟩  -- x ∉ s: feed a would-be hs through Or.inl into h; x ∉ t: likewise via Or.inr
  · intro h hst                -- backward: h : x ∈ sᶜ ∩ tᶜ (i.e. ¬x∈s ∧ ¬x∈t), hst : x ∈ s ∨ x ∈ t; goal is False
    rcases hst with hs | ht      -- case on which disjunct of hst holds
    · exact h.1 hs                -- h.1 : x ∉ s contradicts hs : x ∈ s
    · exact h.2 ht                -- h.2 : x ∉ t contradicts ht : x ∈ t
```

---

### `Set.Subset.trans`

`⊆` is transitive because `→` composes: unfold both subset hypotheses to
`∀ x, x ∈ s → x ∈ t` and `∀ x, x ∈ t → x ∈ u`, then chain the two
implications at each `x`.

```lean
s ⊆ t → t ⊆ u → s ⊆ u
```

**Term mode:**
```lean
example (s t u : Set α) : s ⊆ t → t ⊆ u → s ⊆ u :=
  fun h1 h2 _x hx => h2 (h1 hx)
```

**Tactic mode:**
```lean
example (s t u : Set α) : s ⊆ t → t ⊆ u → s ⊆ u := by
  intro h1 h2 x hx     -- assume h1 : s ⊆ t, h2 : t ⊆ u, an arbitrary x, and hx : x ∈ s
  exact h2 (h1 hx)     -- h1 hx : x ∈ t, then h2 applied to that gives x ∈ u
```


<div class="issue-box">📝 <a href="https://github.com/kevinsullivan/Lean4CS1/issues/new">Report an issue</a> with this section</div>

