import PhaseTwo.ManuscriptLateClassicalA
import PhaseTwo.ManuscriptLateG2

/-! # Corollary 12.5, type G₂ by descent from SL₄

The fundamental weights are integral combinations of roots. On the
semisimple commutator group they span the whole character lattice.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.PhaseTwo.AC CharTwo.DegreeTable
set_option autoImplicit false
set_option maxHeartbeats 980000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
open CharTwo.G2SL4 CharTwo.Lattice
attribute [local instance] SL4.finite_type

def g2_weights (hs : DerivedCover.Semisimple G) (ht : HasType d typeG2) :
    SimplyConnected ht := by
  let w : Fin 2 → F.P := fun i => if i = 0 then (2:ℤ) • ht.simple 0 + ht.simple 1
    else (3:ℤ) • ht.simple 0 + (2:ℤ) • ht.simple 1
  have hw (i j : Fin 2) : Lattice.pair (w i) (ht.simpleCoroot j) = if i = j then 1 else 0 := by
    by_cases hi : i = 0
    · simp only [w,ite_eq_left hi,add_pair,smul_pair,HasType.simpleCoroot,HasType.simple,ht.cartan]
      rw [hi]
      fin_cases j <;> decide
    simp only [w,ite_eq_right hi,add_pair,smul_pair,HasType.simpleCoroot,HasType.simple,ht.cartan]
    rw [show i = 1 by omega]
    fin_cases j <;> decide
  refine ⟨w,hw,eq_top_iff.mpr ?_⟩
  intro x _
  have he : ∑ i, Lattice.pair x (ht.simpleCoroot i) • w i = x := by
    apply DerivedCover.restriction_injective hs.reductive hs.perfect d
    funext a
    obtain ⟨j,rfl⟩ := ht.simpleEquiv.surjective a
    change Lattice.pair _ (ht.simpleCoroot j) = Lattice.pair x (ht.simpleCoroot j)
    rw [sum_pair,Finset.sum_eq_single j]
    · rw [smul_pair,hw,ite_eq_left rfl,mul_one]
    · intro i _ hij
      rw [smul_pair,hw,ite_eq_right hij,mul_zero]
    · simp
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem semisimple_G2 (hs : DerivedCover.Semisimple G) (ht : HasType d typeG2) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  let := (Rep.paired_domains hs.reductive).1
  let := SL4.cone_isDomain K
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let := Algebra.FiniteType.isNoetherianRing K G.Cone
  let sc := g2_weights hs ht
  let L := AstraSprint.SL4.lieIsoPsl4_of_G2 hs.reductive ht sc
  have h := sl4_torsor_of_iso L hs.reductive ht sc
  obtain ⟨hn,hg⟩ := of_type (SL4.reductive K) (of_A (SL4.reductive K) (SL4.stdData_hasType K))
  apply ConeDescent.descend L.pullCone.toRingHom (L.pullCone_injective hs.reductive) _ h.cover hn hg
  let := L.pullCone.toRingHom.toAlgebra
  obtain ⟨b,_⟩ := h.basis
  exact Module.Finite.of_basis b

end
end PhaseTwo.ManuscriptLate.Classical
