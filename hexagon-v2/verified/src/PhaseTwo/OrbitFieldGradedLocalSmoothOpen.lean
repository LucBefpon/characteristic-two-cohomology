import PhaseTwo.OrbitFieldGradedLocalLinearIso
import PhaseTwo.ChartAway
import CharTwo.LocalSmoothUniversal

/-! # An explicit smooth principal open in any integral affine variety -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open Rep Chart Local.Thickening CharTwo.ExtensionA204.IntegrationDischarge

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem unit_small {p : R →ₐ[K] S} (hp : Function.Surjective p) (hs : Small p)
    {r : R} (hu : IsUnit (p r)) : IsUnit r := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨a,rfl⟩ := hp b
  have hh : p (1-r*a) = 0 := by rw [map_sub,map_one,map_mul,hb,sub_self]
  have he := hs _ _ hh hh
  exact isUnit_iff_exists_inv.mpr ⟨a*(1+(1-r*a)),by
    calc
      _ = 1 - (1-r*a)*(1-r*a) := by ring
      _ = 1 := by rw [he,sub_zero]⟩

/-- A universal first-order correction which is good at r
gives the lifting property on the corresponding principal open. -/
theorem smooth_away {ι : Type} (π : MvPolynomial ι K →ₐ[K] A)
    (hπ : Function.Surjective π) {r : Neighborhood π} (hr : r ∈ good (small π)) :
    InfSmooth K (Localization.Away (Local.Thickening.project π r)) := by
  let t := Local.Thickening.project π r
  intro R S _ _ _ _ p hp hs f
  let y := f.comp (loc K t)
  have hu : IsUnit (y t) := (loc_unit K t).map f
  obtain ⟨v,hv⟩ := universal π p hp hs y
  obtain ⟨g,hg,hg'⟩ := hr
  have hgv (x) : p ((v.comp g) x) = p (v x) := by rw [AlgHom.comp_apply,hv,hv,hg]
  have hvu : IsUnit (p (v r)) := by rw [hv]; exact hu
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (unit_small hp hs hvu)
  let c := affine hs v (v.comp g) v hgv (fun _ => rfl) d
  have hc : RingHom.ker (Local.Thickening.project π).toRingHom ≤ RingHom.ker c.toRingHom := by
    intro x hx
    change v x + d*(v (g x) - v x) = 0
    rw [hg' _ hx,map_mul,map_sub,map_one]
    calc
      _ = v x - (v r*d)*v x := by ring
      _ = 0 := by rw [hd,one_mul,sub_self]
  let w := (Local.Thickening.project π).liftOfSurjective (project_onto π hπ) c hc
  have hw : p.comp w = y := by
    apply AlgHom.ext
    intro a
    obtain ⟨x,rfl⟩ := project_onto π hπ a
    rw [AlgHom.comp_apply,show w = _ from rfl,AlgHom.liftOfSurjective_apply]
    exact (affine_mod _ _ _ _ _ _ _ _).trans (hv _)
  have ht : IsUnit (w t) := unit_small hp hs (by rw [← AlgHom.comp_apply,hw]; exact hu)
  exact ⟨awayLiftAlgHom w ht,loc_ext (by rw [AlgHom.comp_assoc,loc_eval]; exact hw)⟩

theorem smooth_open [Algebra.FiniteType K A] [IsDomain A] [CharP K 2] [IsAlgClosed K] :
    ∃ t : A, t ≠ 0 ∧ InfSmooth K (Localization.Away t) := by
  obtain ⟨ι,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨r,hr,hn⟩ := good_nonzero π hπ
  exact ⟨_,hn,smooth_away π hπ hr⟩

end
end PhaseTwo.OrbitFieldGradedLocal
