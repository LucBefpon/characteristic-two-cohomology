import PhaseTwo.HeightImageGeometric

/-! # Surjectivity iff the Levi roots form a union of whole components -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


/-- Every ambient irreducible component meeting a Levi root lies in the Levi.
The representatives in this definition are positive, even without a common chamber. -/
def WholeComponents (d : F.Data) (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P) : Prop :=
  ∀ a ∈ d.roots, u.component u.roots (imageRoot u e a) ⊆ d.roots.image (imageRoot u e)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {d : F.Data} {u : P.Data} (redH : H.Reductive) (redG : G.Reductive)
    (hi : ι.ClosedImmersion) (h : Matches ι e)

include redH redG hi h

theorem retained_all_iff : (∀ i : d.Λ, Retained d u e i.val) ↔ WholeComponents d u e := by
  constructor
  · intro hall a ha
    have hs (b) (hb : b ∈ d.roots) : 0 < Lattice.pair d.rootSum (d.coroot b) := by
      rw [rootSum,sum_pair]
      exact (d.index_geometry redH).1.signed.strictly_dominant hb
    have hr : d.rootSum ∈ d.Λ := (d.mem_Λ _).mpr
      ⟨(d.orderSectionData redH).opposes.sum_fixed,fun b hb => (hs _ hb).le⟩
    apply hall ⟨d.rootSum,hr⟩ _ (image_mem redG hi h d u ha)
    intro hz
    have he := abs_pair redG hi h d u ha d.rootSum
    rw [show Lattice.pair (e d.rootSum) (u.coroot _) = 0 from hz,abs_zero,abs_of_pos (hs _ ha)] at he
    exact (hs a ha).ne he
  intro hu i
  rw [retained_iff redH redG hi h d u,absolute_equal redH redG hi h d u]
  intro b hb
  obtain ⟨hb,hout⟩ := Finset.mem_sdiff.mp hb
  have ho (a) (ha : a ∈ d.roots) : Lattice.pair (e a) (u.coroot b) = 0 := by
    by_contra hn
    apply hout
    apply hu a ha
    apply mem_component.mpr
    apply Linked.step (.refl (image_mem redG hi h d u ha)) hb
    unfold imageRoot
    split
    · exact hn
    rwa [neg_pair,neg_ne_zero]
  have ht := (d.orderSectionData redH).expansion.twice i.property.1
  have hz : Lattice.pair (e (i.val+i.val)) (u.coroot b) = 0 := by
    rw [ht,map_sum,sum_pair]
    apply Finset.sum_eq_zero
    intro a ha
    rw [map_smul,smul_pair,ho a (d.recursion.subset ha),mul_zero]
  rw [map_add,add_pair] at hz
  omega

theorem supported_all_iff : (∀ z : d.Cartan, Supported u e z) ↔ WholeComponents d u e := by
  rw [← retained_all_iff redH redG hi h]
  refine ⟨fun hs i => ?_,fun h _ i hi' => (hi' (h i)).elim⟩
  by_contra hn
  let v := ((d.orderSectionData redH).normalized i)
  have hz := hs (d.cartanFamily.incl i v.f) i hn
  rw [d.cartanFamily.incl_val i v.f,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] at hz
  exact one_ne_zero (v.norm.symm.trans (congrFun hz 1))

omit h in
theorem surjective_iff {S : Type}
    [CommRing S] [Algebra K S] {Y : H.AlgebraAction S}
    (hs : Standard ι e d u) {W : Type} [CommRing W] [Algebra K W]
    (D : d.HeightIso Y) (φ : W →ₐ[K] d.GrW Y)
    (hφ : ∀ z, z ∈ φ.range ↔ Supported u e (D.equiv z)) :
    Function.Surjective φ ↔ WholeComponents d u e := by
  rw [← supported_all_iff redH redG hi hs.torus]
  refine ⟨fun hv z => ?_,fun hv z => (hφ z).mpr (hv (D.equiv z))⟩
  obtain ⟨y,rfl⟩ := D.equiv.surjective z
  exact (hφ y).mp (hv y)


end
end PhaseTwo.HeightImage
