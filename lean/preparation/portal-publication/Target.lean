import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic

open scoped BigOperators

abbrev LoopyEdge := ℕ × ℕ
abbrev OrdinaryLoopyPolynomial := MvPolynomial ℕ (Polynomial ℤ)

/-- All edge endpoints and all nonzero stored loop counts lie in the vertex set. -/
def loopyGraphValid (V : Finset ℕ) (E : List LoopyEdge) (loops : ℕ → ℕ) : Prop :=
  (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V) ∧ ∀ v, v ∉ V → loops v = 0

def loopyContractVertex (a b v : ℕ) : ℕ :=
  if v = b then a else v

def loopyContractEdge (a b : ℕ) (e : LoopyEdge) : LoopyEdge :=
  (loopyContractVertex a b e.1, loopyContractVertex a b e.2)

def loopyAddLoop (loops : ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Function.update loops a (loops a + 1)

def loopyContractLoops (loops : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ := fun v =>
  if v = a then loops a + loops b + 1 else if v = b then 0 else loops v

/-- Definition 1.1. Contraction retains the processed edge as a loop, and deletion
is weighted by the coefficient variable `t`. Pending loops go into the loop count. -/
noncomputable def ordinaryLoopy : Finset ℕ → List LoopyEdge → (ℕ → ℕ) →
    OrdinaryLoopyPolynomial
  | V, [], loops => ∏ v ∈ V, MvPolynomial.X (loops v)
  | V, (a, b) :: E, loops =>
      if a = b then
        ordinaryLoopy V E (loopyAddLoop loops a)
      else
        ordinaryLoopy (V.erase b) (E.map (loopyContractEdge a b))
          (loopyContractLoops loops a b) +
          MvPolynomial.C Polynomial.X * ordinaryLoopy V E loops
termination_by V E loops => E.length
decreasing_by all_goals simp_wf

def loopyIncidence (e : LoopyEdge) (v : ℕ) : ℕ :=
  (if e.1 = v then 1 else 0) + if e.2 = v then 1 else 0

def loopyPendingDegree : List LoopyEdge → ℕ → ℕ
  | [], _ => 0
  | e :: E, v => loopyIncidence e v + loopyPendingDegree E v

def loopyDegree (E : List LoopyEdge) (loops : ℕ → ℕ) (v : ℕ) : ℕ :=
  2 * loops v + loopyPendingDegree E v

/-- Each vertex contributes one degree, including an isolated vertex of degree zero. -/
def loopyDegreeMultiset (V : Finset ℕ) (E : List LoopyEdge) (loops : ℕ → ℕ) :
    Multiset ℕ :=
  V.val.map (loopyDegree E loops)

/-- Kirillov–Nenashev–Shapiro–Vaintrob, arXiv:2609.07728v1, Problem 11.4. -/
def wishpool_target_prop : Prop :=
  ∀ (V W : Finset ℕ) (E F : List LoopyEdge) (loops otherLoops : ℕ → ℕ),
    loopyGraphValid V E loops → loopyGraphValid W F otherLoops →
    ordinaryLoopy V E loops = ordinaryLoopy W F otherLoops →
    loopyDegreeMultiset V E loops = loopyDegreeMultiset W F otherLoops
