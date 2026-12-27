import PhaseTwo.ManuscriptLatePfEliminate

/-! # Corollary 12.2, the eliminated polynomial presentation and relation minimality -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]
open MvPolynomial (X aeval)
variable {a b : Fin n}

def rest (b : Fin n) (q : Eqn n) : Prop := retain b q ∧ 2 ≤ degree q

def reducedEqn (K : Type) [Field K] (a : Fin n) (q : Eqn n) : Free K a :=
  substitute K a (equation K q)

def reducedIdeal (K : Type) [Field K] (a : Fin n) (F : Eqn n → Prop) : Ideal (Free K a) :=
  Ideal.span {x | ∃ q, F q ∧ x = reducedEqn K a q}

abbrev AlgebraOf (K : Type) [Field K] (n : ℕ) := Polys K n ⧸ presentation K n

def present (K : Type) [Field K] (a : Fin n) : Free K a →ₐ[K] AlgebraOf K n :=
  (Ideal.Quotient.mkₐ K (presentation K n)).comp (inject K a)

def generators (K : Type) [Field K] (a : Fin n) (i : Var a) : AlgebraOf K n := present K a (X i)

theorem one_le (a : Fin n) : 1 ≤ n := by have := a.isLt; omega

theorem retain_trace (b : Fin n) (h : 1 ≤ n) : retain b (traceEq n h) :=
  show Wanted n 1 from ⟨0,rfl,by omega⟩

theorem sub_kernel {F : Eqn n → Prop} (h : 1 ≤ n) (ht : F (traceEq n h))
    (a : Fin n) (x : Polys K n) :
    substitute K a x ∈ reducedIdeal K a (fun q => F q ∧ 2 ≤ degree q) ↔ x ∈ ideal K F := by
  let J := reducedIdeal K a (fun q => F q ∧ 2 ≤ degree q)
  let φ := Ideal.Quotient.mkₐ K (ideal K F)
  have he : φ (equation K (traceEq n h)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (member ht)
  constructor
  · have hl : J ≤ RingHom.ker (φ.comp (inject K a)).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      change φ (inject K a (substitute K a (equation K q))) = 0
      rw [sub_retract φ h he]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (member hq.1)
    intro hx
    have hh : φ (inject K a (substitute K a x)) = 0 := hl hx
    rw [sub_retract φ h he] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh
  have hl : ideal K F ≤ J.comap (substitute K a).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    change substitute K a (equation K q) ∈ J
    by_cases hd : 2 ≤ degree q
    · exact Ideal.subset_span ⟨q,⟨hq,hd⟩,rfl⟩
    have hh : q = traceEq n h := by
      cases q with
      | vec _ | mat _ _ _ => exact False.elim (hd le_rfl)
      | coeff s hs _ =>
        change ¬2 ≤ s at hd
        have : s = 1 := by omega
        subst s
        rfl
    rw [hh,sub_trace]
    exact J.zero_mem
  exact fun hx => hl hx

theorem present_surjective (a : Fin n) : Function.Surjective (present K a) := by
  let φ := Ideal.Quotient.mkₐ K (presentation K n)
  have he : φ (equation K (traceEq n (one_le a))) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [minimal_sufficient a]
    exact member (retain_trace a _)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (presentation K n) y
  exact ⟨substitute K a x,sub_retract φ _ he a x⟩

theorem present_kernel (a b : Fin n) :
    RingHom.ker (present K a).toRingHom = reducedIdeal K a (rest b) := by
  ext x
  change Ideal.Quotient.mk (presentation K n) (inject K a x) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,minimal_sufficient b,← sub_kernel _ (retain_trace b (one_le b)) a,
    sub_inject]
  rfl

theorem minimal_relations (hn : 3 ≤ n) (a b : Fin n) {q : Eqn n} (hq : rest b q) :
    reducedEqn K a q ∉ reducedIdeal K a (fun t => rest b t ∧ t ≠ q) := by
  let F := fun t => retain b t ∧ t ≠ q
  have ht : F (traceEq n (one_le b)) := by
    refine ⟨retain_trace b _,?_⟩
    intro he
    have hd := hq.2
    rw [← he] at hd
    exact Nat.not_succ_le_self _ hd
  have he : (fun t => rest b t ∧ t ≠ q) = (fun t => F t ∧ 2 ≤ degree t) := by
    funext t
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [he,reducedEqn,sub_kernel _ ht]
  exact indispensable hn b hq.1

end
end PhaseTwo.ManuscriptLate.Pf
