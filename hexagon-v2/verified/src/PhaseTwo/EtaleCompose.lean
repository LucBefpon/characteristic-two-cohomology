import PhaseTwo.EtaleLarge
import PhaseTwo.ChartModel

/-!
# Composition, cancellation and restriction to principal opens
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
variable {g : S →ₐ[K] T}

theorem Certificate.jet (H : Certificate f) (x : S →ₐ[K] K) : JetAt f x := by
  intro D _ _ z hn a ha
  have hz : Function.Surjective z :=
    fun k => ⟨algebraMap K D k, z.commutes k⟩
  exact H.lifts hz hn a x ha

theorem Lifts.comp (hg : Lifts g) (hf : Lifts f) : Lifts (g.comp f) := by
  intro D E _ _ _ _ z hz hn a u ha
  obtain ⟨b,⟨hb,hb'⟩,vb⟩ := hf hz hn a (u.comp g) ha
  obtain ⟨c,⟨hc,hc'⟩,vc⟩ := hg hz hn b u hb
  refine ⟨c,⟨hc,by rw [← AlgHom.comp_assoc,hc',hb']⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  apply vc
  exact ⟨hd,vb _ ⟨by rw [← AlgHom.comp_assoc,hd],hd'⟩⟩

theorem Lifts.ascend (H : Lifts (g.comp f)) (hf : Lifts f) : Lifts g := by
  intro D E _ _ _ _ z hz hn a u ha
  have h : z.comp (a.comp f) = (u.comp g).comp f := by rw [← AlgHom.comp_assoc,ha]
  obtain ⟨b,⟨hb,hb'⟩,hu⟩ := H hz hn (a.comp f) u h
  refine ⟨b,⟨hb,(hf hz hn _ _ h).unique ⟨?_,?_⟩ ⟨ha,rfl⟩⟩,?_⟩
  · rw [← AlgHom.comp_assoc,hb]
  · rw [AlgHom.comp_assoc,hb']
  rintro c ⟨hc,hc'⟩
  exact hu c ⟨hc,by rw [← AlgHom.comp_assoc,hc']⟩

theorem lifts_loc (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] (b : B) :
    Lifts (loc K b) := by
  intro D E _ _ _ _ z hz hn a u ha
  have hb : IsUnit (a b) := by
    apply lift_unit hz hn
    rw [← AlgHom.comp_apply,ha]
    exact (loc_unit K b).map u
  refine ⟨awayLiftAlgHom a hb,⟨loc_ext ?_,loc_eval hb⟩,fun _ h => loc_ext (h.2.trans (loc_eval hb).symm)⟩
  rw [AlgHom.comp_assoc,loc_eval,ha]

theorem Certificate.comp [Algebra.FiniteType K R] [Algebra.FiniteType K T]
    (hg : Certificate g) (hf : Certificate f) : Certificate (g.comp f) :=
  Lifts.certificate (Lifts.comp hg.lifts hf.lifts)

theorem certificate_loc (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (b : B) : Certificate (loc K b) := by
  let := loc_type K b
  exact Lifts.certificate (lifts_loc K b)


end
end PhaseTwo.Etale

