import PhaseTwo.ManuscriptEarlyLocalTransfers
import PhaseTwo.ManuscriptEarlyLocalOrigin

/-! # The maps on the two varieties and the square-zero scheme -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

open CharTwo.Local.Pairs MvPolynomial Stabilization

variable {J : Type} {D : Differential K A} {x : A →ₐ[K] K} (hx : ∀ a, x (D.d a) = 0)
    {P : Differential K (Q J K)} (hp : ∀ a, O K J (P.d a) = 0) {n : ℕ}

local notation "Nι" => Fin n
local notation "o" => O K (Slots Nι J)
local notation "T" => total Nι P

structure Products (n : ℕ) where
  scheme : Arrow (zeroAt D x hx) (origin (zeroAt P (O K J) hp) n)
  cone : Arrow (coneAt D x hx) (origin (coneAt P (O K J) hp) n)
  cohom : Arrow (D.descend x hx)
    (origin (K := K) (R := P.H) (P.descend (O K J) hp) n)
  reduced : ∀ a, cone.f (reduction D a) = mapAlgHom (reduction P) (scheme.f a)
  evaluation : ∀ a, cone.f (D.eval a) =
    double (Fin n) P.Cone (mapAlgHom P.eval (cohom.f a))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Fintype J]
    (m : Scaled D (total (Fin n) P))

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Fintype J] in
theorem reduction_models (a : ZeroRing D) :
    coneModel (I := Fin n) P (m.onCone (reduction D a)) =
      mapAlgHom (reduction P) (zeroModel (I := Fin n) P (m.onZero a)) := by
  obtain ⟨b,rfl⟩ := proj_surj D a
  change coneModel (I := Fin n) P ((T).restrict (m.f b)) =
    mapAlgHom (reduction P) (zeroModel (I := Fin n) P (proj (T) (m.f b)))
  rw [coneModel_restrict,zeroModel_proj,axis,axis,AlgHom.comp_apply,AlgHom.comp_apply]
  apply MvPolynomial.ext
  intro d
  rw [mapAlgHom_apply,mapAlgHom_apply,mapAlgHom_apply,coeff_map,coeff_map,coeff_map]
  rfl

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Fintype J] in
theorem evaluation_models (a : D.H) :
    coneModel (I := Fin n) P (m.onCone (D.eval a)) =
      double Nι P.Cone (mapAlgHom P.eval ((homology (I := Fin n) P).symm (m.onH a))) := by
  have h := DFunLike.congr_fun m.evaluation a
  rw [AlgHom.comp_apply,AlgHom.comp_apply] at h
  rw [← h,← Stabilization.evaluation,AlgEquiv.apply_symm_apply]

def products (h : (o).comp m.f = x) (hf : JetAt m.f (o)) (hu : (o) m.u ≠ 0) :
    Products hx hp n where
  scheme := (m.zeroArrow h hf hu).trans (Arrow.iso (zeroModel (I := Fin n) P) (origin_zero P n hp))
  cone := (m.coneArrow h hf hu).trans (Arrow.iso (coneModel (I := Fin n) P) (origin_cone P n hp))
  cohom := (m.cohomArrow h hf hu).trans (Arrow.isoInv (homology (I := Fin n) P) (origin_homology P n hp))
  reduced := reduction_models m
  evaluation := evaluation_models m

end
end PhaseTwo.Manuscript.Local
