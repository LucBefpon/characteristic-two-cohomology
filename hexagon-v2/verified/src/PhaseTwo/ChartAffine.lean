import PhaseTwo.ChartTrans
import PhaseTwo.ChartPoly
import PhaseTwo.RepProductMove

/-! # Polynomial extension of principal-open pointed models -/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {f : R →ₐ[K] B} {g : B →ₐ[K] C}

open MvPolynomial
variable {ι : Type} {m n : ℕ}

theorem map_constants (f : R →ₐ[K] B) :
    (mapAlgHom (σ := ι) f).comp (constants K ι R) = (constants K ι B).comp f := by
  apply AlgHom.ext
  intro r
  change mapAlgHom f (MvPolynomial.C r) = MvPolynomial.C (f r)
  rw [mapAlgHom_apply,map_C]
  rfl

theorem poly_map_jet {w : MvPolynomial ι B →ₐ[K] K}
    (hf : JetAt f (w.comp (constants K ι B))) : JetAt (mapAlgHom f) w := by
  intro D _ _ v hv p hp
  have hm : v.comp (p.comp (constants K ι R)) = (w.comp (constants K ι B)).comp f := by
    rw [← AlgHom.comp_assoc,hp,AlgHom.comp_assoc,map_constants,AlgHom.comp_assoc]
  obtain ⟨a,⟨ha,ha'⟩,hu⟩ := hf _ v hv _ hm
  let b := poly a (fun j : ι => p (X j))
  have hb : v.comp b = w := by
    apply poly_ext
    · intro r
      exact (congrArg v (poly_C _ _ _)).trans (DFunLike.congr_fun ha r)
    intro i
    rw [AlgHom.comp_apply,show b = _ from rfl,poly_X,← AlgHom.comp_apply,hp,
      AlgHom.comp_apply,mapAlgHom_apply,map_X]
  have hb' : b.comp (mapAlgHom f) = p := by
    apply poly_ext
    · intro r
      rw [AlgHom.comp_apply,mapAlgHom_apply,map_C,show b = _ from rfl,poly_C]
      exact DFunLike.congr_fun ha' r
    intro i
    rw [AlgHom.comp_apply,mapAlgHom_apply,map_X,show b = _ from rfl,poly_X]
  refine ⟨b,⟨hb,hb'⟩,?_⟩
  rintro l ⟨hl,hl'⟩
  have he : l.comp (constants K ι B) = a := hu _ ⟨by rw [← AlgHom.comp_assoc,hl],
    by rw [AlgHom.comp_assoc,← map_constants,← AlgHom.comp_assoc,hl']⟩
  apply poly_ext
  · intro r
    rw [show b = _ from rfl,poly_C]
    exact DFunLike.congr_fun he r
  intro i
  rw [show b = _ from rfl,poly_X,← hl',AlgHom.comp_apply,mapAlgHom_apply,map_X]

theorem ModelAt.polynomial (h : ModelAt x y) (n : ℕ) :
    ModelAt (origin x n) (origin y n) := by
  obtain ⟨t,u,φ,hu,hu',hφ⟩ := h
  let d : MvPolynomial (Fin n) B := MvPolynomial.C t
  let a := loc K d
  let b := a.comp (constants K (Fin n) B)
  let i := awayLiftAlgHom b (show IsUnit (b t) from loc_unit K d)
  have hi : i.comp (loc K t) = b := loc_eval _
  let j := poly i (fun s : Fin n => a (X s))
  have hj : j.comp (mapAlgHom (loc K t)) = a := by
    apply poly_ext
    · intro r
      rw [AlgHom.comp_apply,mapAlgHom_apply,map_C,show j = _ from rfl,poly_C]
      exact DFunLike.congr_fun hi r
    intro r
    rw [AlgHom.comp_apply,mapAlgHom_apply,map_X,show j = _ from rfl,poly_X]
  have hunit : IsUnit (origin y n d) := by
    rw [show d = _ from rfl,origin_C,← hu]
    exact (loc_unit K t).map u
  let v := awayLiftAlgHom (origin y n) hunit
  have hv : v.comp a = origin y n := loc_eval _
  have hvj : v.comp j = origin u n := by
    have hvi : v.comp i = u := by
      apply loc_ext
      rw [AlgHom.comp_assoc,hi,show b = _ from rfl,← AlgHom.comp_assoc,hv,hu]
      exact AlgHom.ext fun r => origin_C _ _ r
    apply poly_ext
    · intro r
      rw [AlgHom.comp_apply,show j = _ from rfl,poly_C,origin_C]
      exact DFunLike.congr_fun hvi r
    intro k
    rw [AlgHom.comp_apply,show j = _ from rfl,poly_X,← AlgHom.comp_apply,hv,origin_X,origin_X]
  have hjet : JetAt j v := jet_ascend (f := mapAlgHom (loc K t))
    (by rw [hj];exact loc_jet _) (poly_map_jet (loc_jet _))
  refine ⟨d,v,j.comp (mapAlgHom φ),hv,?_,hjet.comp (poly_map_jet ?_)⟩
  · rw [← AlgHom.comp_assoc,hvj,origin_map,hu']
  rw [hvj,show (origin u n).comp (constants K (Fin n) _) = u from
    AlgHom.ext fun r => origin_C _ _ r]
  exact hφ


end
end PhaseTwo.Chart
