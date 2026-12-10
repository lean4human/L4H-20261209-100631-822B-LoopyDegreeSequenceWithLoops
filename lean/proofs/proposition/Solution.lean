-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Factorization.Combinatorics.LoopyDegreeSequence

open D5.S3.Factorization.Combinatorics.LoopyDegreeSequence

private theorem ordinaryLoopy_eq_upstream
    (V : Finset ℕ) (E : List LoopyEdge) (loops : ℕ → ℕ) :
    ordinaryLoopy V E loops = loopy V E loops := by
  unfold loopy
  induction hlen : E.length using Nat.strong_induction_on generalizing V E loops with
  | h n ih =>
    cases E with
    | nil => simp only [ordinaryLoopy, loopyAux]
    | cons e E =>
      obtain ⟨a, b⟩ := e
      have hlt : E.length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_self _
      by_cases hab : a = b
      · have hAddLoop : loopyAddLoop loops a = addLoop loops a := rfl
        simpa only [ordinaryLoopy, loopyAux, ite_eq_left hab, ← hAddLoop] using
          ih E.length hlt V E (loopyAddLoop loops a) rfl
      · have hContractEdge : loopyContractEdge a b = contractEdge a b := rfl
        have hContractLoops : loopyContractLoops loops a b = contractLoops loops a b := rfl
        have hmap : (E.map (loopyContractEdge a b)).length = E.length :=
          by simp only [List.length_map]
        have hcontract :=
          ih E.length hlt (V.erase b) (E.map (loopyContractEdge a b))
            (loopyContractLoops loops a b) hmap
        have hdelete := ih E.length hlt V E loops rfl
        simpa only [ordinaryLoopy, loopyAux, ite_eq_right hab, ← hContractEdge,
          ← hContractLoops] using
          congrArg₂ (fun p q : OrdinaryLoopyPolynomial => p + MvPolynomial.C Polynomial.X * q)
            hcontract hdelete

private theorem loopyDegreeMultiset_eq_upstream
    (V : Finset ℕ) (E : List LoopyEdge) (loops : ℕ → ℕ) :
    loopyDegreeMultiset V E loops = degreeMultiset V E loops := by
  have hPending (v : ℕ) : loopyPendingDegree E v = pendingDegree E v := by
    induction E with
    | nil => rfl
    | cons e E ih =>
      simp only [loopyPendingDegree, pendingDegree, loopyIncidence, incidence, ih]
  have hDegree : loopyDegree E loops = degree E loops := by
    funext v
    exact congrArg (fun d => 2 * loops v + d) (hPending v)
  unfold loopyDegreeMultiset degreeMultiset
  rw [hDegree]

theorem wishpool_solution : wishpool_target_prop := by
  intro V W E F loops otherLoops hG hH hL
  have hUpstream : loopy V E loops = loopy W F otherLoops := by
    simpa only [ordinaryLoopy_eq_upstream] using hL
  simpa only [loopyDegreeMultiset_eq_upstream] using
    loopy_determines_degree_multiset V W E F loops otherLoops hG hH hUpstream
