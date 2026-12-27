import PhaseTwo.EtaleNil
import PhaseTwo.ChartAway

/-!
# An open with unique lifting across all nilpotent surjections
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R S T D E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [CommRing D] [CommRing E] [Algebra K R] [Algebra K S] [Algebra K T]
    [Algebra K D] [Algebra K E]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}
    {t : T} {x : S →ₐ[K] K} {z : D →ₐ[K] E}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge

def Lifts (f : R →ₐ[K] S) : Prop :=
  ∀ {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    {z : D →ₐ[K] E}, Function.Surjective z → IsNilpotent (RingHom.ker z) →
    ∀ (a : R →ₐ[K] D) (u : S →ₐ[K] E), z.comp a = u.comp f →
    ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a

theorem lifts_open [CharP K 2] (P : FrobSquare f i j h) (Q : InverseAt h t) :
    Lifts ((loc K (h t)).comp f) := by
  intro D E _ _ _ _ z hz hn a u ha
  obtain ⟨b,⟨hb,hb'⟩,hb₁⟩ := lift_nil P Q hz hn a (u.comp (loc K (h t)))
    (by rw [AlgHom.comp_assoc,ha]) ((loc_unit K (h t)).map u)
  have hu : IsUnit (b (h t)) := by
    apply lift_unit hz hn
    rw [← AlgHom.comp_apply,hb]
    exact (loc_unit K _).map u
  refine ⟨awayLiftAlgHom b hu,⟨loc_ext ?_,?_⟩,?_⟩
  · rw [AlgHom.comp_assoc,loc_eval,hb]
  · rw [← AlgHom.comp_assoc,loc_eval,hb']
  rintro c ⟨hc,hc'⟩
  apply loc_ext
  rw [loc_eval]
  exact hb₁ _ ⟨by rw [← AlgHom.comp_assoc,hc],by rw [AlgHom.comp_assoc,hc']⟩

theorem near [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (hf : JetAt f x) : ∃ d : S, x d = 1 ∧ Lifts ((loc K d).comp f) := by
  let := x.toRingHom.domain_nontrivial
  let := f.toRingHom.domain_nontrivial
  obtain ⟨T,_,_,_,i,j,h,P⟩ := frob_square f
  obtain ⟨t,ht,hi⟩ := P.near hf
  exact ⟨h t,ht,lifts_open P hi⟩


end
end PhaseTwo.Etale

