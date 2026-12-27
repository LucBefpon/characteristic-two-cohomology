import PhaseTwo.DerivedCoverPrincipal

/-!
# The normal closure of the lifted coroot torus
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

theorem normal_torus_no_finite [IsAlgClosed K] {X : Type} [Group X]
    (t : (I → Kˣ) →* X) : NoFiniteImage (Subgroup.normalClosure (Set.range t)) := by
  let H := Subgroup.normalClosure (Set.range t)
  intro Y _ _ φ x
  have h : H ≤ φ.ker.map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨_,⟨s,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨p,rfl⟩ := isConj_iff.mp h
    choose u hu using fun i => roots_units (s i) (Nat.card_pos (α := Y))
    have he : u^(Nat.card Y) = s := funext fun i => (Pi.pow_apply _ _ _).trans (hu i)
    have hu' : t u ∈ H := Subgroup.subset_normalClosure ⟨u,rfl⟩
    let y : H := ⟨p * t u * p⁻¹,Subgroup.Normal.conj_mem _ hu' p⟩
    refine ⟨y^(Nat.card Y),?_,?_⟩
    · change φ (y^(Nat.card Y)) = 1
      rw [map_pow,pow_card_eq_one']
    change (p*t u*p⁻¹)^(Nat.card Y) = p*t s*p⁻¹
    rw [conj_pow,← map_pow,he]
  obtain ⟨v,hv,e⟩ := h x.property
  exact (show v = x from Subtype.ext e) ▸ (show φ v = 1 from hv)

theorem root_in_normal [Infinite K] {H : Subgroup (G.Point K)} [H.Normal]
    (q : F.Parameter a) (b : F.Y) (hne : Lattice.pair a b ≠ 0)
    (ht : ∀ z : Kˣ, F.T.τ (cocharacter b z) ∈ H) (x : K) : q.u x ∈ H := by
  obtain ⟨z,hz⟩ : ∃ z : Kˣ, z ^ Lattice.pair a b ≠ 1 := by
    by_contra! h
    exact hne (powers_separate h)
  let c : K := ↑(z ^ Lattice.pair a b)
  have hc : c - 1 ≠ 0 := sub_ne_zero.mpr fun e => hz (Units.ext e)
  let s := x/(c-1)
  have he : c*s + -s = x := by
    rw [← sub_eq_add_neg,← sub_one_mul,show s = _ from rfl,mul_div_cancel₀ _ hc]
  have h := H.mul_mem (ht z) (Subgroup.Normal.conj_mem
    _ (H.inv_mem (ht z)) (q.u s))
  rw [← mul_assoc,← mul_assoc,q.scales,character_pair,q.inverse,← q.add,he] at h
  exact h

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem sc_normal (red : G.Reductive) (d : F.Data) :
    Subgroup.normalClosure (Set.range (scTorusMap d K)) = _root_.commutator (G.Point K) := by
  let H := Subgroup.normalClosure (Set.range (scTorusMap d K))
  let := red.domain
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨t,rfl⟩
    exact sc_mem red d t
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  rw [← simple_eq red p]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,ha,hs,t,ht⟩
  have hm (z : Kˣ) : F.T.τ (cocharacter (d.coroot a) z) ∈ H := by
    let i : Node d := ⟨a,hs⟩
    have h : corootProduct d K (Pi.mulSingle i z) = cocharacter (d.coroot a) z := by
      funext j
      change (∏ k : Node d, Pi.mulSingle i z k ^ d.coroot k.val j) = z ^ d.coroot a j
      rw [Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro k _ hk
        rw [Pi.mulSingle_eq_of_ne hk,one_zpow]
      exact fun hh => (hh (Finset.mem_univ i)).elim
    exact Subgroup.subset_normalClosure ⟨Pi.mulSingle i z,by
      rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,h]⟩
  rcases ht with rfl|rfl
  · exact root_in_normal (p.root a ha).plus _ (by rw [(d.reflection a ha).1];decide) hm t
  exact root_in_normal (p.root a ha).minus _ (by rw [neg_pair,(d.reflection a ha).1];decide) hm t

end
end PhaseTwo.DerivedCover

