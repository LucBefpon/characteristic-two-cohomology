import PhaseTwo.ManuscriptChowGeneric
import CharTwo.VertexOrbitOpenGeneric

/-!
# Exactness over the locus of generic freeness
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open CharTwo.OrbitOpen
variable [Algebra R A] [Algebra R B]
    {s : R} {p : A →ₗ[R] B}

theorem lift_span (h : BasisOn R B s) (hp : Function.Surjective p) :
    ∃ W : Submodule R A, (∀ w ∈ W, p w = 0 → w = 0) ∧
      ∀ x, ∃ n : ℕ, ∃ w ∈ W, p (s^n • x) = p w := by
  obtain ⟨J,v,hv,hs⟩ := h
  choose u hu using fun i => hp (v i)
  let l := Finsupp.linearCombination R u
  have he (c : J →₀ R) : p (l c) = Finsupp.linearCombination R v c := by
    unfold l
    rw [Finsupp.apply_linearCombination,show p ∘ u = v from funext hu]
  refine ⟨l.range,?_,?_⟩
  · rintro _ ⟨c,rfl⟩ hc
    have hi : Function.Injective (Finsupp.linearCombination R v) := hv
    have h₀ := hi (show Finsupp.linearCombination R v c = Finsupp.linearCombination R v 0 by
      rw [← he,hc,map_zero])
    rw [h₀,map_zero]
  intro x
  obtain ⟨n,hn⟩ := hs (p x)
  rw [← Finsupp.range_linearCombination] at hn
  obtain ⟨c,hc⟩ := hn
  exact ⟨n,l c,⟨c,rfl⟩,by rw [he,hc,map_smul]⟩

theorem exact_after (h : BasisOn R B s) (hp : Function.Surjective p) (J : Ideal R)
    (x : A) (hx : x ∈ J • (⊤ : Submodule R A)) (hz : p x = 0) :
    ∃ n : ℕ, s^n • x ∈ J • p.ker := by
  obtain ⟨W,hi,hw⟩ := lift_span h hp
  have hi' : J • (⊤ : Submodule R A) ≤ saturation s (W ⊔ J • p.ker) := by
    apply Submodule.smul_le.mpr
    intro r hr y _
    obtain ⟨n,w,hW,he⟩ := hw y
    have hk : s^n • y - w ∈ p.ker := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
    refine ⟨n,Submodule.mem_sup.mpr ⟨_,W.smul_mem r hW,_,Submodule.smul_mem_smul hr hk,?_⟩⟩
    rw [← smul_add,add_sub_cancel,smul_comm]
  obtain ⟨n,hn⟩ := hi' hx
  obtain ⟨w,hw',y,hy,he⟩ := Submodule.mem_sup.mp hn
  have hy' : p y = 0 := Submodule.smul_le_right hy
  have hv := congrArg p he
  rw [map_add,hy',add_zero,map_smul,hz,smul_zero] at hv
  rw [hi w hw' hv,zero_add] at he
  exact ⟨n,he ▸ hy⟩

end
end PhaseTwo.ManuscriptChow
