import PhaseTwo.ManuscriptOrbitModelsDense

/-!
# Tangent comparisons on the full reduced loci

For any Lie point and a conjugate of its paired involution the tangent
comparison is homogeneous. The Lie germ is étale locally a homogeneous
cone. The latter assertion uses the open representative only to obtain
one such cone, without specifying it as the final local model.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}

theorem conical_mark
    (h₀ : t.comp (groupRestrict red a) = (expPoint red b).val.eval)
    (hl : l.comp (lieRestrict a) = G.model.atVector b.val) :
    HasConicalModel l := by
  by_cases he : (expPoint red b).val = 1
  · obtain ⟨_,rfl⟩ := vertex_marks h₀ hl he
    exact ⟨_,_,_,lie_finite red a,_,conical red a,ModelAt.refl _⟩
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨n,hn,hi,ho,w,hw,_⟩ := exists_open_normalizer red d _ (expPoint red b).property
  obtain ⟨y,hy,_,hy',v,hv,_⟩ := exists_open_normalizer red d _ (expPoint red a).property
  obtain ⟨s,π,hs,h⟩ := anti_exists hw hi
  obtain ⟨C,_,_,_,Q,redQ,V,dQ,j,u,z,_,_,_,_,_,_,hm⟩ :=
    paired_models d h h₀ hl hy hy' hv hn ho hw he
  let := lie_finite redQ z
  exact ⟨_,_,_,poly_type K (Fin (p_w d w + r_w w)) (Coord z.property),
    _,(conical redQ z).affine _,hm⟩

theorem marks (red : G.Reductive) (b : Null G) (hi : n^2 = 1)
    (hc : IsConj (expPoint red b).val n) :
    ∃ (a : Null G) (e : G.Involutions ≃ₐ[K] GroupCoord red a)
      (f : G.Cone ≃ₐ[K] Coord a.property) (t : GroupCoord red a →ₐ[K] K)
      (l : Coord a.property →ₐ[K] K),
      t.comp (groupRestrict red a) = (expPoint red b).val.eval ∧
      l.comp (lieRestrict a) = G.model.atVector b.val ∧
      t.comp e.toAlgHom = involutionEval n hi ∧
      l.comp f.toAlgHom = coneEval b.val b.property := by
  obtain ⟨a,e,f,he,hf,_,_⟩ := dense_iff red
  let t := (atE red b).comp e.symm.toAlgHom
  let l := (coneEval b.val b.property).comp f.symm.toAlgHom
  have ht : t.comp e.toAlgHom = atE red b := by
    apply AlgHom.ext
    intro z
    simp only [t,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  have hl : l.comp f.toAlgHom = coneEval b.val b.property := by
    apply AlgHom.ext
    intro z
    simp only [l,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  let Y := G.involutionAction red.smooth
  let u := AlgEquiv.ofAlgHom (Y.act g⁻¹) (Y.act g)
    (by rw [← Y.act_mul,inv_mul_cancel,Y.act_one])
    (by rw [← Y.act_mul,mul_inv_cancel,Y.act_one])
  refine ⟨a,u.trans e,f,t,l,?_,?_,?_,hl⟩
  · rw [← he,← AlgHom.comp_assoc,ht]
    rfl
  · rw [← hf,← AlgHom.comp_assoc,hl]
    rfl
  change t.comp (e.toAlgHom.comp (Y.act g⁻¹)) = _
  rw [← AlgHom.comp_assoc,ht]
  exact (CharTwo.Extension.Splitting.involutionEval_translate red.smooth
    (expPoint red b).property hi g hg).symm

theorem ambient (red : G.Reductive) (b : Null G) (hi : n^2 = 1)
    (hc : IsConj (expPoint red b).val n) :
    let l := coneEval b.val b.property
    let t := involutionEval n hi
    HasConicalModel l ∧ Compares K (RingHom.ker t) (RingHom.ker l) ∧ EqualAt t l := by
  obtain ⟨a,e,f,t,l,ht,hl,he,hf⟩ := marks red b hi hc
  let := lie_finite red a
  let := Multiplicity.group_finite red a
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  exact ⟨(conical_mark ht hl).change f hf,
    ((Cone.compares ht hl).left (equivalent_equiv e he)).right (equivalent_equiv f hf).symm,
    (EqualAt.of_equiv e he).trans ((Slice.comparison ht hl).trans (EqualAt.of_equiv f hf).symm)⟩

end PhaseTwo.ManuscriptOrbit.Models
