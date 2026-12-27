import PhaseTwo.ManuscriptLateMixedComponent

/-! # Corollary 12.5, removing a type B, D or G₂ component -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.DegreeTable CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open Diagram
variable {F : G.Flag} {d : F.Data} {J : H.Flag} {e : J.Data}
    {n : ℕ} {T : CartanSystem n} {ι : H.Hom G} {P : Finset (Node d)}
attribute [local instance] tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def Property (G : AffineGroup K A) := IsIntegrallyClosed G.Cone ∧ Stable K G.Cone

def Source (K : Type) [Field K] [CharP K 2] (m : ℕ) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [Algebra K B] [Algebra.FiniteType K B] ⦃H : AffineGroup K B⦄
    ⦃J : H.Flag⦄ (e : J.Data), Semisimple H → DerivedCover.SimplyConnected H →
    NoEF e → Fintype.card (Node e) ≤ m → Property H

def Known (K : Type) [Field K] [CharP K 2] (T : CartanSystem n) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [Algebra K B] [Algebra.FiniteType K B] ⦃H : AffineGroup K B⦄
    ⦃J : H.Flag⦄ ⦃e : J.Data⦄, Semisimple H → DerivedCover.SimplyConnected H →
    HasType e T → Property H

theorem combine [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    (red : G.Reductive) (rh : H.Reductive) (rl : L.Reductive)
    (u : (prodGroup H L).Isomorphism G) (hh : Property H) (hl : Property L) : Property G := by
  have hp := Blocks.reductive rh rl
  have hi := ConeDescent.injective hp red (isogeny_of_iso u)
  have hj := Classical.closed_cone (ι := u.hom) u.coordinates.surjective
  obtain ⟨v⟩ := cones rh rl
  let q := (AlgEquiv.ofBijective u.hom.pullN ⟨hi,hj⟩).trans v
  let := cones_domain rh rl
  let := (paired_domains red).1
  let := cone_tensor rh rl hh.1 hl.1
  let : Algebra.FiniteType K L.Cone := Algebra.FiniteType.of_surjective _ L.polyD.restrict_surjective
  exact ⟨IsIntegrallyClosed.of_equiv q.symm.toRingEquiv,Stable.of_iso q (hh.2.prod hl.2)⟩

theorem peel {m : ℕ} (hs : Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (hd : NoEF d) (hm : Fintype.card (Node d) ≤ m) (ih : ∀ k < m, Source K k)
    (hn : 0 < n) (c : Component d T) (ht : Known K T) : Property G := by
  let S := Finset.univ.image c.node
  obtain ⟨B,_,_,_,H,J,e,ι,⟨h⟩⟩ := Blocks.exists_factor hs hc d S
  obtain ⟨C,_,_,_,L,U,b,κ,⟨g⟩⟩ := Blocks.exists_factor hs hc d Sᶜ
  have ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0 := by
    intro i hi j hj
    have hn := Finset.mem_compl.mp hj
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    have hne : c.node t ≠ j := fun he => hn (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,he⟩)
    have ht := (root_structure K G hs.reductive F d).1.support
    have hz : off d (c.node t) j = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (off_nonneg ht _ _)
      obtain ⟨u,hu⟩ := c.closed t j hp
      exact hn (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩)
    apply (cartan_zero _ _).mpr
    rw [off_entry,ite_eq_right hne,hz,sub_zero]
  choose f hf using fun i => (h.region (c.node i)).mp
    (Finset.mem_image_of_mem c.node (Finset.mem_univ _))
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      apply c.injective
      rw [← hf,← hf,he]
    intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((h.region _).mpr ⟨i,rfl⟩)
    exact ⟨j,h.injective ((hf j).trans hj)⟩
  have ht' : HasType e T := ⟨Equiv.ofBijective f hb,by
    intro i j
    change cartan e (f i) (f j) = _
    rw [h.entry,hf,hf,c.entries]⟩
  have hs' : S.Nonempty := ⟨_,Finset.mem_image_of_mem c.node (Finset.mem_univ (⟨0,hn⟩ : Fin n))⟩
  have hl := ih _ (lt_of_lt_of_le (smaller g hs') hm) b g.semisimple g.simply
    ((complement g ho).noEF hd) le_rfl
  obtain ⟨u,_⟩ := Blocks.factorization hs hc h g ho
  exact combine hs.reductive h.semisimple.reductive g.semisimple.reductive u
    (ht h.semisimple h.simply ht') hl

end
end PhaseTwo.ManuscriptLate.Mixed
