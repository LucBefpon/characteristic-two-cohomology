import PhaseTwo.ManuscriptDegreesInversion
import CharTwo.ExampleG2SL4Cohomology

/-! # A Lie algebra involution exchanging opposite root lines -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Opposition
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights
open PhaseTwo.Manuscript.Parabolic

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)

def basis : Module.Basis (SubIndex F d.signedRoots) K G.lie :=
  Module.Basis.mk (subFrame_linearIndependent p hp (Finset.Subset.refl _))
    (subLie_signedRoots_eq_top p hp ht).ge

theorem basis_eq (i : SubIndex F d.signedRoots) :
    basis hp ht i = subFrame p (Finset.Subset.refl _) i :=
  Module.Basis.mk_apply _ _ _

def changeSign : Module.End K G.lie :=
  (basis hp ht).constr K (fun i => match i with
    | Sum.inl j => toralVec F j
    | Sum.inr a => rootVec p (-a.val) (d.signed_neg a.property))

theorem on_toral (i : Fin F.rank) : changeSign hp ht (toralVec F i) = toralVec F i := by
  change changeSign hp ht (subFrame p (Finset.Subset.refl _) (Sum.inl i)) = _
  rw [← basis_eq hp ht,changeSign,Module.Basis.constr_basis]

theorem on_root (ha : a ∈ d.signedRoots) :
    changeSign hp ht (rootVec p a ha) = rootVec p (-a) (d.signed_neg ha) := by
  change changeSign hp ht (subFrame p (Finset.Subset.refl _) (Sum.inr ⟨a,ha⟩)) = _
  rw [← basis_eq hp ht,changeSign,Module.Basis.constr_basis]

omit [Algebra.FiniteType K A] in
theorem root_eq (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) (e : a=b) :
    rootVec p a ha = rootVec p b hb := by subst b;rfl

theorem on_torus {x : G.lie} (hx : x ∈ subgroupLie F.T.τ.range) :
    changeSign hp ht x = x := by
  rw [← (toralFrame F).span] at hx
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    exact on_toral hp ht i
  | zero => exact map_zero _
  | add x y _ _ h k => rw [map_add,h,k]
  | smul c x _ h => rw [map_smul,h]

theorem squares_to_id (x : G.lie) : changeSign hp ht (changeSign hp ht x) = x := by
  have h : (changeSign hp ht).comp (changeSign hp ht) = LinearMap.id := by
    apply (basis hp ht).ext
    intro i
    rw [basis_eq,LinearMap.comp_apply,LinearMap.id_apply]
    cases i with
    | inl i => rw [subFrame,on_toral,on_toral]
    | inr a =>
      rw [subFrame,on_root,on_root]
      exact root_eq _ _ (neg_neg _)
  exact DFunLike.congr_fun h x

theorem toral_bracket (i : Fin F.rank) (ha : a ∈ d.signedRoots) :
    changeSign hp ht (G.model.ad (toralVec F i) (rootVec p a ha)) =
      G.model.ad (changeSign hp ht (toralVec F i)) (changeSign hp ht (rootVec p a ha)) := by
  rw [toralVec_ad_weight F i (rootVec_weight p ha),map_smul,on_toral,on_root,
    toralVec_ad_weight F i (rootVec_weight p _),neg_neg,neg_pair,Int.cast_neg,
    CharTwo.neg_eq]

theorem bracket (hd : d.NoDouble) (hu : Coherent p)
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) :
    changeSign hp ht (G.model.ad (rootVec p a ha) (rootVec p b hb)) =
      G.model.ad (changeSign hp ht (rootVec p a ha)) (changeSign hp ht (rootVec p b hb)) := by
  rw [on_root,on_root]
  by_cases hc : a+b ∈ d.signedRoots
  · rw [ad_rootVec_eq_bracketCoeff p hp ha hb hc,map_smul,on_root,opposite_bracket hp hd hu ha hb hc]
  by_cases hz : a+b = 0
  · have hm := (rootVec_weight p ha).ad (rootVec_weight p hb)
    rw [← neg_add,hz,neg_zero] at hm
    rw [on_torus hp ht (ht _ hm),G.model.ad_symm]
    have he : b = -a := by rw [←neg_add_cancel_left a b,hz,add_zero]
    rw [root_eq (p := p) hb (d.signed_neg ha) he,
      root_eq (p := p) ha (d.signed_neg hb) (by rw [he,neg_neg])]
  have hn : -a + -b ∉ d.signedRoots := by
    rw [←neg_add]
    exact fun h => hc (by simpa only [neg_neg] using d.signed_neg h)
  rw [ad_rootVec_eq_zero_of_not_mem p hp ha hb hz hc,map_zero,
    ad_rootVec_eq_zero_of_not_mem p hp _ _ (by rw [←neg_add];exact neg_ne_zero.mpr hz) hn]


end Opposition

end
end PhaseTwo.ManuscriptDegrees
