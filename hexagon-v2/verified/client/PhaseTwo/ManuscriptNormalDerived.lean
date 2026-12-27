import PhaseTwo.ManuscriptNormalDescent

/-!
# Passage from the derived subgroup to the reductive group

Every rank-one representative is a product of root group elements.
Density of its cascade product suffices for equality of the two reduced
involution schemes, even with a non-smooth central intersection.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

open CharTwo.Symbol CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Derived
variable [IsAlgClosed K] [CharP K 2]

theorem cascade_derived (p : d.RootGroups) :
    p.n ∈ _root_.commutator (G.Point K) := by
  suffices ∀ l, p.nList l ∈ _root_.commutator (G.Point K) from this _
  intro l
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons i l ih =>
    have h := root_mem (p.member i) (d.recursion.subset i.property) 1
    change (p.member i).n * p.nList l ∈ _
    rw [Root.representative]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h.1 h.2) h.1) ih

variable [Algebra.FiniteType K A]

theorem derived (red : G.Reductive) :
    Function.Bijective (Hull.incl (_root_.commutator (G.Point K))).pullI := by
  let H := _root_.commutator (G.Point K)
  let ι := Hull.incl H
  constructor
  · obtain ⟨F⟩ := flag_existence K G red
    obtain ⟨d⟩ := F.data_exists red
    obtain ⟨rc⟩ := d.cascadeParameters_exist red
    obtain ⟨p,_,he⟩ := rc.extend red
    obtain ⟨hn,_,o,_⟩ := DefectGood.cascade_rows red rc he
    intro a b hab
    apply o.group.detects.injective
    apply G.separating_of_smooth red.smooth
    intro g
    have hc : g * p.n * g⁻¹ ∈ ι.point.range := by
      rw [show ι.point.range = H from derived_range red]
      exact Subgroup.Normal.conj_mem _ (cascade_derived p) g
    obtain ⟨y,hy⟩ := hc
    have hy2 : y^2 = 1 := by
      apply Hull.point_inj H
      change ι.point (y^2) = ι.point 1
      rw [map_pow,map_one,hy,conj_pow,hn,mul_one,mul_inv_cancel]
    obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ a
    obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ b
    have hg (z : A) := DFunLike.congr_fun (involution_orbit_test p.n hn red.smooth g) z
    have hb : base K p.n = p.n := by ext u; exact Algebra.algebraMap_self_apply _
    simp only [AlgHom.comp_apply,hb,← hy] at hg
    rw [hg,hg]
    exact congrArg (involutionEval y hy2) hab
  intro a
  obtain ⟨b,rfl⟩ := Inversion.restrict_surjective (Hull.scheme H).σ a
  obtain ⟨u,rfl⟩ := Hull.onto H b
  exact ⟨Inversion.restrict G.σ u,rfl⟩

theorem involutions (red : G.Reductive) : IsIntegrallyClosed G.Involutions := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  let := kernelChars_finite (root_structure K G red F d).1.support
  obtain ⟨B,_,_,_,Y,π,hπ,⟨b⟩⟩ := exists_based red d
  obtain ⟨e,_⟩ := b.diagonal hπ
  obtain ⟨q⟩ := embedding e
  have h := derived_reductive red
  have hs := semisimple_of_perfect hπ.reductive
    (isogeny_perfect hπ.reductive hπ.isogeny (hull_perfect red))
  let := q.normal hπ hs h
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofBijective _ (derived red)).symm.toRingEquiv

end
end PhaseTwo.ManuscriptNormal
