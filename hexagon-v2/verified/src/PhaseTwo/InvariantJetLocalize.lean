import PhaseTwo.InvariantJet
import PhaseTwo.ChartAway
import CharTwo.VertexOrbitOpenLocalDegree

/-!
# Localization at corresponding elements under an inclusion containing squares
-/
namespace PhaseTwo.InvariantJet
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C S T D : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
    [CommRing S] [CommRing T] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K C]
    [Algebra K S] [Algebra K T] [Algebra K D]
    {i : B →ₐ[K] A} {j : S →ₐ[K] C} {f : A →ₐ[K] C} {h : B →ₐ[K] S}
    {x : C →ₐ[K] K} {y : S →ₐ[K] K}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge

variable {b : B} {d : A} {g : Localization.Away b →ₐ[K] Localization.Away d}

theorem localized_squares (hs : Local.Squares i.toRingHom) (hb : i b = d^2)
    (he : g.comp (loc K b) = (loc K d).comp i) :
    Local.Squares g.toRingHom := by
  intro x
  obtain ⟨n,y,hxy⟩ := IsLocalization.Away.surj d x
  change x * (loc K d d)^n = loc K d y at hxy
  obtain ⟨z,hz⟩ := hs y
  change i z = y^2 at hz
  obtain ⟨v,hv⟩ := ((loc_unit K b).pow n).exists_left_inv
  have hv' : g v * ((loc K d d)^n)^2 = 1 := by
    have ht := congrArg g hv
    rw [map_mul,map_one,map_pow,← AlgHom.comp_apply,he,AlgHom.comp_apply,hb,
      map_pow,← pow_mul,Nat.mul_comm,pow_mul] at ht
    exact ht
  refine ⟨loc K b z * v,?_⟩
  change g _ = _
  apply (((loc_unit K d).pow n).pow 2).mul_right_cancel
  rw [map_mul,← AlgHom.comp_apply g,he,AlgHom.comp_apply,hz,map_pow,
    mul_assoc,hv',mul_one,← mul_pow,hxy]

theorem localized_inj [IsDomain A] (hi : Function.Injective i) (hd : d ≠ 0)
    (he : g.comp (loc K b) = (loc K d).comp i) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,y,hxy⟩ := IsLocalization.Away.surj b x
  change x * (loc K b b)^n = loc K b y at hxy
  have ht := congrArg g hxy
  rw [map_mul,hx,zero_mul,← AlgHom.comp_apply,he] at ht
  have h : Function.Injective ((loc K d).comp i) := (OrbitOpen.away_injective hd).comp hi
  have hy : y = 0 := h (ht.symm.trans (map_zero _).symm)
  rw [hy,map_zero] at hxy
  exact ((loc_unit K b).pow n).mul_left_eq_zero.mp hxy

variable [IsDomain B] [IsDomain A]

theorem localized_degree [IsDomain (Localization.Away b)] [IsDomain (Localization.Away d)]
    (hi : Function.Injective i) (hd : d ≠ 0) (hb : b ≠ 0) (hg : Function.Injective g)
    (he : g.comp (loc K b) = (loc K d).comp i) :
    Degree.degree g.toRingHom hg = Degree.degree i.toRingHom hi := by
  have h₁ := Degree.degree_comp (algebraMap B (Localization.Away b))
    (OrbitOpen.away_injective hb) g.toRingHom hg
  have h₂ := Degree.degree_comp i.toRingHom hi (algebraMap A (Localization.Away d))
    (OrbitOpen.away_injective hd)
  rw [OrbitOpen.localization_degree b hb,one_mul] at h₁
  rw [OrbitOpen.localization_degree d hd,mul_one] at h₂
  exact h₁.trans ((Degree.degree_congr _ _ _ (fun x => DFunLike.congr_fun he x)).trans h₂.symm)

theorem localize (hi : Function.Injective i) (hs : Local.Squares i.toRingHom)
    (hd : d ≠ 0) (hb : i b = d^2) :
    letI := IsLocalization.Away.isDomain (Localization.Away d) hd
    letI := IsLocalization.Away.isDomain (Localization.Away b) (show b ≠ 0 from fun h =>
      pow_ne_zero 2 hd (hb.symm.trans (by rw [h,map_zero])))
    ∃ g : Localization.Away b →ₐ[K] Localization.Away d,
      g.comp (loc K b) = (loc K d).comp i ∧ Local.Squares g.toRingHom ∧
      ∃ hg : Function.Injective g, Degree.degree g.toRingHom hg = Degree.degree i.toRingHom hi := by
  have hn : b ≠ 0 := fun h => pow_ne_zero 2 hd (hb.symm.trans (by rw [h,map_zero]))
  let := IsLocalization.Away.isDomain (Localization.Away d) hd
  let := IsLocalization.Away.isDomain (Localization.Away b) hn
  have hu : IsUnit (((loc K d).comp i) b) := by
    rw [AlgHom.comp_apply,hb,map_pow]
    exact (loc_unit K d).pow 2
  let g := awayLiftAlgHom _ hu
  have he : g.comp (loc K b) = (loc K d).comp i := loc_eval hu
  have hg := localized_inj hi hd he
  exact ⟨g,he,localized_squares hs hb he,hg,localized_degree hi hd hn hg he⟩

end
end PhaseTwo.InvariantJet

