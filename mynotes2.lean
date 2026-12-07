-- 10/26

inductive myOption (α : Type) where
| none : myOption α
| some (a : α) : myOption α

def dec : Nat → myOption Nat
| 0 => myOption.none
| (n' + 1) => myOption.some n'



inductive myList (α : Type) where
| nil : myList α
| cons (a : α) (l : myList α) : myList α -- cons means "constructor"

def head : myList α → myOption α
| myList.nil => myOption.none
| myList.cons h t => myOption.some h

def myFold
{α : Type}
(f : α → α → α)
(id : α) : List α → α
| [] => id -- [] is another way to say List.nil
| h::t => f h (myFold f id t) -- h::t is another way to say List.cons h t

#eval myFold Nat.add 0 []
#eval myFold Nat.add 0 [1, 2, 3]

def myFold'
{α : Type}
(f : α → α → α)
(f_assoc : ∀ a b c : α, f (f a b) c = f a (f b c)) -- now with proof of associativity
(id : α)
(f_id : ∀ a : α, f a id = a ∧ f id a = a) -- and proof of identity
: List α → α
| [] => id -- [] is another way to say List.nil
| h::t => f h (myFold' f f_assoc id f_id t) -- h::t is another way to say List.cons h t

def myMap {α β : Type} (f : α → β) : List α → List β
| [] => []
| h::t => f h :: myMap f t

#eval myMap (fun n => n*n) [1, 2, 3]



-- 10/28
-- 2nd highest bid, auction theory

-- Option, List, and Tree are containers, they are type to type builders
-- ex: when List gets type Nat, it makes type List Nat
#check List

-- look at how size fun works in E12 notes
-- and read the rest of the chapter



-- 11/2
-- moving on to E13: torsors
-- a Group is a monoid with an inverse function
-- groups are symmetry preserving transformations?
-- simple group: can't be broken down into smaller groups
-- Torsor: originless plane where points live, can move between points with vectors
-- torsor over a group?



-- 11/4
--onto E14
-- a Monoid is a set with addition
-- a Group is a set with addition and subtraction
-- a Ring is a set with addition, subtraction, and multiplication
-- a Field is a set with addition, subtraction, multiplication, and division

-- a Vector Space is a Group of vectors and a Field of scalars, with a scalar multiplication operation
-- a Module is a Group of vectors and a Ring of scalars, with a scalar multiplication operation

-- Fin n represents natural numbers less than n, so Fin 3 is {0, 1, 2}
-- kind of works like natural numbers mod n
-- (1 : Fin 3) + (2 : Fin 3) = 0 (3 is out of bounds, so it wraps around to 0)

-- *** Group Nat is a "typeclass instance" of Group, it is instantiated for type Nat
-- vector space vs affine space?
-- affine space is torsor over module?
-- read about types of groups in E12, there's like cyclic groups
-- Torsor is set of points with Group action?


-- 11/9

-- structure keyword is like inductive, but it only has one constructor
-- class keyword vs instance keyword: class is like a typeclass, instance is like an implementation of that typeclass?
-- inferInstance keyword: tells Lean to search database for an instance of a typeclass
-- read E13 and E14


-- 11/11
-- set vs bag / multiset: set has no duplicates, bag can have duplicates
-- multiset is a set with multiplicity
-- so bag is like unordered list

-- Semi-ring is a set with addition and multiplication (but no subtraction)
-- &Truth startup does software verification


-- 11/16
-- you can fold over graph
-- graph good for modeling networks
-- tropical semi-ring used in network calculus

-- things we've learned:
-- embedding propositional logic
-- embedding predicate logic
-- embedding abstract algebra (monoid, group, fold, map)

-- what's next: set theory


-- 11/18
-- Tony Hoare's Hoare Logic - rules to prove correctness of programs
-- Henry Petroski engineering design book: "Design Paradigms"
-- read over graph fold stuff
-- type class - defines an abstract interface, you can overload it with diff implementations

-- 11/23

-- predicate is function from alpha to prop
-- can define set as membership predicate
-- set {1,2,3} defined as predicate of: fun n => (n = 1 ∨ n = 2 ∨ n = 3)
-- subbing in value 1 gets proposition that (1 = 1 ∨ 1 = 2 ∨ 1 = 3)
-- cool tactics: simp, decide
-- tactics are like proof shortcuts, they can be used to prove propositions
-- look over E17
-- a binary relation is any subset of the product set (could be empty, strict subset, full relation)
-- a Semi-ring is a set with addition and multiplication (but no subtraction)
-- &Truth startup does software verification


-- 11/30
-- first order logic vs higher order logic:
-- first order logic quantifies over sets
-- higher order logic can quantify over functions and predicates too

-- moving into relations (like relational database)

inductive Dog
| A
| B
| C
| D
| E

open Dog

def Friendly (d : Dog) : Prop := -- the Friendly predicate is a function that takes a Dog and returns a Prop
  d = A ∨ d = E

def Friendly' : Dog → Prop := -- different way to write same predicate
  fun (d : Dog) => (d = A ∨ d = E)

theorem FriendlyA : Friendly A :=
  Or.inl rfl

theorem NotFriendlyB : ¬ Friendly B :=
  fun (h : Friendly B) => match h with
  | Or.inl h => nomatch h
  | Or.inr h => nomatch h

def White (d : Dog) : Prop :=
  d = A ∨ d = C

theorem WhiteA : White A :=
  Or.inl rfl

def FriendlyAndWhite (d : Dog) : Prop :=
  Friendly d ∧ White d

theorem FriendlyAndWhiteA : FriendlyAndWhite A :=
  And.intro FriendlyA WhiteA

-- read set theory chap
-- really study the table
-- practice how to write Set complement in Lean
-- skim over relations chap
-- software foundations book series by a guy from UPenn, 6-7 vols

-- 12/2
-- relation is predicate on pairs of elements from sets
-- example properties of relations:
-- single valued (each element maps to at most one element)
-- reflexive, symmetric, transitive...

-- diff between abbrev and def:
-- abbrev is like a type alias, it doesn't create a new type
-- def creates a new definition, which can be used to define functions or predicates

-- take a look at E17 sets tactic mode
-- what is term mode vs tactic mode
-- what is the power of decide

inductive Person where
| Tom
| Mary
| Joe
| Lu

open Person

inductive ID : Person → Nat → Prop where
| J1 : ID Joe 1
| M2 : ID Mary 2
| T3 : ID Tom 3
| J4 : ID Joe 4

example : ¬ (ID Joe 3) :=
  fun h => nomatch h


-- 12/7
-- framing lemmas / axioms - things that are not allowed to change in a program
-- daphne - programming language for writing provably correct programs

-- relations - set of pairs, any subset of the universal set of pairs
-- other properties of relations:
-- antisymmetric - if (a,b) and (b,a) are in the relation, then a = b
-- ex: ≤ is antisymmetric, because if a ≤ b and b ≤ a, then a = b
-- asymmetric - if (a,b) is in the relation, then (b,a) is not in the relation
-- ex: < is asymmetric, because if a < b, then b < a is not true

-- partial order - a relation that is reflexive, antisymmetric, and transitive
-- ex: subset is a partial order on sets
-- it is reflexive because every set is a subset of itself
-- it is antisymmetric because if A ⊆ B and B ⊆ A, then A = B
-- it is transitive because if A ⊆ B and B ⊆ C, then A ⊆ C
