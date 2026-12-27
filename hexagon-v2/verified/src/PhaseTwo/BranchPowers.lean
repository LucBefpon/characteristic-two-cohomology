import PhaseTwo.MultiplicityLocalJets
import CharTwo.StrongModule
import Mathlib.RingTheory.Nakayama

/-!
# The relative Frobenius spans near a rational point

It is enough to approximate every element by pullbacks in the adic
topology. This holds also after passage to any closed subvariety.
-/
namespace PhaseTwo.Branch
open CharTwo PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {f : R →ₐ[K] B} {v : B →ₐ[K] K}

def Approx (f : R →ₐ[K] B) (v : B →ₐ[K] K) : Prop :=
  ∀ (n : ℕ) (b : B), ∃ r, f r - b ∈ (RingHom.ker v)^(n+1)

theorem approx_of_jet (h : JetAt f v) : Approx f v := h.approximate

theorem Approx.quotient {C : Type} [CommRing C] [Algebra K C] {g : B →ₐ[K] C}
    {w : C →ₐ[K] K} (h : Approx f (w.comp g)) (hg : Function.Surjective g) :
    Approx (g.comp f) w := by
  intro n c
  obtain ⟨b,rfl⟩ := hg c
  obtain ⟨r,hr⟩ := h n b
  refine ⟨r,?_⟩
  rw [AlgHom.comp_apply,← map_sub]
  exact preserves_power (f := g) (y := w) rfl _ hr

theorem Approx.factor {A : Type} [CommRing A] [Algebra K A]
    {g : A →ₐ[K] B} {p : A →ₐ[K] R} (h : Approx g v) (he : g = f.comp p) :
    Approx f v := by
  intro n b
  obtain ⟨a,ha⟩ := h n b
  rw [he] at ha
  exact ⟨p a,ha⟩

variable [CharP B 2]
def imageSpan (f : R →ₐ[K] B) (e : ℕ) : Submodule B (Push B e) :=
  Submodule.span B (Set.range (fun r => Push.put e (f r)))

omit [Algebra K B] in
theorem put_map_iff (I : Ideal B) (e : ℕ) (b : B) :
    Push.put e b ∈ I • (⊤ : Submodule B (Push B e)) ↔
    b ∈ I.map (iterateFrobenius B 2 e) := by
  let := (iterateFrobenius B 2 e).toAlgebra
  exact Iff.of_eq (congrArg (b ∈ ·) (Ideal.smul_top_eq_map (S := B) I))

variable [Algebra.FiniteType K B] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem Approx.span (h : Approx f v) (e : ℕ) :
    ⊤ ≤ imageSpan f e ⊔ RingHom.ker v • (⊤ : Submodule B (Push B e)) := by
  let := Algebra.FiniteType.isNoetherianRing K B
  let I := RingHom.ker v
  let F := iterateFrobenius B 2 e
  have hle : I ≤ (I.map F).radical := fun _ ha => ⟨2^e,Ideal.mem_map_of_mem F ha⟩
  obtain ⟨q,hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Ideal.fg_of_isNoetherianRing I)
  intro b _
  obtain ⟨z,rfl⟩ := (Push.put e).surjective b
  obtain ⟨r,hr⟩ := h q z
  have hmem : Push.put e (z - f r) ∈ I • (⊤ : Submodule B (Push B e)) := by
    rw [put_map_iff]
    apply hq
    rw [← neg_sub]
    exact Ideal.pow_le_pow_right (by omega : q ≤ q+1) (Submodule.neg_mem _ hr)
  refine Submodule.mem_sup.mpr ⟨Push.put e (f r),Submodule.subset_span ⟨r,rfl⟩,_,hmem,?_⟩
  rw [map_sub,add_sub_cancel]

theorem Approx.near (h : Approx f v) (e : ℕ) :
    ∃ d, v d = 1 ∧ ∀ b, Push.put e (d^(2^e) * b) ∈ imageSpan f e := by
  let : Module.Finite B (Push B e) := Push.finite_iff.mpr (Normalization.finite_power K e)
  obtain ⟨d,hd,hd'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl (h.span e)
  refine ⟨d,?_,fun b => hd' (Submodule.smul_mem_pointwise_smul (Push.put e b) d ⊤
    Submodule.mem_top)⟩
  change v (d-1) = 0 at hd
  rwa [map_sub,map_one,sub_eq_zero] at hd

end
end PhaseTwo.Branch

