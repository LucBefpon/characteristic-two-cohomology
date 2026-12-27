import PhaseTwo.SpectrumSquare
import PhaseTwo.TraceCyclic
import PhaseTwo.OrbitFace

/-! # Descent of pointed étale products to the invariant rings -/
namespace PhaseTwo.Spectrum
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C R D S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    [CommRing D] [Algebra K D] [CommRing S] [Algebra K S]
    {i : B →ₐ[K] A} {f : A →ₐ[K] C} {j : S →ₐ[K] C} {k : C →ₐ[K] R}
    {g : D →ₐ[K] R} {q : S →ₐ[K] D} {x : C →ₐ[K] K} {v : D →ₐ[K] K}

open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
variable [CharP K 2] [IsAlgClosed K] [IsDomain A] [IsDomain B] [IsDomain C] [IsDomain D]
    [IsDomain R] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K R]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K R] in
theorem criterion_of_relative
    (hb : StronglyFRegular B)
    (hi : Function.Injective i) (hi' : Local.Squares i.toRingHom)
    (hj : JetAt f x)
    (hk : Function.Injective k) (hk' : Local.Squares k.toRingHom)
    (hg : Function.Injective g) (hg' : Local.Squares g.toRingHom)
    (hc : ∀ b, k (f (i b)) ∈ g.range)
    (hpt : ∀ c d, k c = g d → x c = v d)
    (hdeg : Degree.degree i.toRingHom hi * Degree.degree k.toRingHom hk ≤
      Degree.degree g.toRingHom hg)
    (hr : Degree.degree (generated i f).val.toRingHom Subtype.val_injective ≤
      Degree.degree i.toRingHom hi) :
    ∃ φ : B →ₐ[K] D, g.comp φ = k.comp (f.comp i) ∧
      v.comp φ = x.comp (f.comp i) ∧ JetAt φ v := by
  let S := generated i f
  let j := S.val
  let h := into i f
  have hinc : j.comp h = f.comp i := rfl
  have hj' : Function.Injective j := Subtype.val_injective
  have hs := InvariantJet.generated_squares (generated_image i f)
  let := generated_type i f
  obtain ⟨q,he⟩ := intermediate hg hg' hc
  have hq : Function.Injective q := fun _ _ e => hj' (hk (by
    rw [← AlgHom.comp_apply,← AlgHom.comp_apply,← he,AlgHom.comp_apply,
      AlgHom.comp_apply,e]))
  have hp := Degree.degree_pos j.toRingHom hj' (finite_of_squares j hj' hs)
  have hp' := Degree.degree_pos k.toRingHom hk (finite_of_squares k hk hk')
  have hbq := field_test hj' hk hg hq he hp hp'
    ((Nat.mul_le_mul_right _ hr).trans hdeg)
  have hvq : v.comp q = x.comp j := AlgHom.ext fun a =>
    (hpt (j a) (q a) (DFunLike.congr_fun he.symm a)).symm
  have hjet : JetAt h (v.comp q) := by
    rw [hvq]
    exact InvariantJet.jet hj hi hi' hj' hinc (generated_image i f)
  let := hb.char
  obtain ⟨s,hs',h1⟩ := Trace.one_step (SplittingDomain.of_stronglyFRegular hb).strong
  have hjet' := jet_birational s h1 hs'.square hjet hq hbq (fourth hg hk' hs he)
  exact ⟨q.comp h,by rw [← AlgHom.comp_assoc,he,AlgHom.comp_assoc,hinc],
    by rw [← AlgHom.comp_assoc,hvq,AlgHom.comp_assoc,hinc],hjet'.comp hjet⟩


end
end PhaseTwo.Spectrum
