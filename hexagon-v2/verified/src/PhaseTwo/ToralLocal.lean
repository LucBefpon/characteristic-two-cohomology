import PhaseTwo.ToralDegree

/-! # Function field estimates after inverting one element -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
open CharTwo.Degree Module
variable [IsDomain R] [IsDomain B] {r : ℕ} {L : Subalgebra K R}
    {t : Fin r → Rˣ} {d : R}


theorem away_domain {d : R} (hd : d ≠ 0) : IsDomain (Localization.Away d) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers d)
  rintro _ ⟨k,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hd)

variable [IsDomain (Localization.Away d)]

theorem loc_inj (K : Type) [Field K] [Algebra K R] (d : R) [IsDomain (Localization.Away d)] :
    Function.Injective (loc K d) := by
  have hd : d ≠ 0 := fun he => (loc_unit K d).ne_zero (by rw [he,map_zero])
  apply IsLocalization.injective (M := Submonoid.powers d)
  rintro _ ⟨k,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hd)

theorem away_fractions (K : Type) [Field K] [Algebra K R] (d : R) [IsDomain (Localization.Away d)] :
    let j := (algebraMap (Localization.Away d) (FractionRing (Localization.Away d))).comp
      (loc K d).toRingHom
    ∀ z, ∃ a b, z = j a / j b := by
  intro j z
  let i := algebraMap (Localization.Away d) (FractionRing (Localization.Away d))
  have hq (x : Localization.Away d) : ∃ a b, i x = j a / j b := by
    obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers d) x
    refine ⟨a,d^k,(eq_div_iff ?_).mpr ?_⟩
    · rw [map_pow]
      exact pow_ne_zero _ ((loc_unit K d).map i).ne_zero
    change i x * i (loc K d (d^k)) = i (loc K d a)
    rw [← map_mul]
    exact congrArg i he
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective (Localization.Away d) z
  obtain ⟨a,b,ha⟩ := hq x
  obtain ⟨u,v,hu⟩ := hq y
  change i x / i y = z at he
  exact ⟨a*v,b*u,by rw [← he,ha,hu,div_div_div_eq,map_mul,map_mul]⟩

theorem degree_bound_away (f : B →ₐ[K] Localization.Away d) (hf : Function.Injective f)
    (hL : ∀ x ∈ L, loc K d x ∈ f.range)
    (h : Generates L t) (hsq : ∀ z : R, z^2 ∈ L)
    {V : Submodule (ZMod 2) (Fin r → ZMod 2)} (hv : Known L t V) :
    CharTwo.Degree.degree f.toRingHom hf * 2 ^ finrank (ZMod 2) V ≤ 2 ^ r := by
  let H := FractionRing (Localization.Away d)
  let j := (algebraMap (Localization.Away d) H).comp (loc K d).toRingHom
  let i := fieldMap f.toRingHom hf
  let := i.toAlgebra
  have hj : Function.Injective j :=
    (IsFractionRing.injective (Localization.Away d) H).comp (loc_inj K d)
  have hl (z) (hz : z ∈ L) : ∃ c : FractionRing B, algebraMap _ H c = j z := by
    obtain ⟨a,ha⟩ := hL z hz
    exact ⟨algebraMap B _ a,(fieldMap_apply f.toRingHom hf a).trans
      (congrArg (algebraMap (Localization.Away d) H) ha)⟩
  exact words_degree j h hj (away_fractions K d) hl hsq hv

end
end PhaseTwo.Toral
