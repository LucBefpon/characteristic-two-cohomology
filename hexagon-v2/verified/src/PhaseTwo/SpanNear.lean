import PhaseTwo.SpanOrbit
import PhaseTwo.BranchPowers

/-! # A first-order regularity criterion for finite square extensions -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


open PhaseTwo.Branch
variable {I C : Type} [CommRing C] [Algebra K C] {f : A →ₐ[K] C}
  {p : C →ₐ[K] K} {z : I → C}

def QuadraticData (f : A →ₐ[K] C) (p : C →ₐ[K] K) (z : I → C) : Prop :=
  (∀ i, p (z i) = 0) ∧ ∀ i, ∃ (a : A) (c : K) (j k : I), z i = f a + c • (z j * z k)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem QuadraticData.approximate (h : QuadraticData f p z) (n : ℕ) (i : I) :
    ∃ a, f a - z i ∈ (RingHom.ker p)^(n+1) := by
  induction n generalizing i with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero,zero_sub,pow_one]
    exact (RingHom.ker p).neg_mem (h.1 i)
  | succ n ih =>
    obtain ⟨a,c,j,k,he⟩ := h.2 i
    obtain ⟨u,hu⟩ := ih j
    obtain ⟨v,hv⟩ := ih k
    let m := RingHom.ker p
    have hf : f v ∈ m := by
      have h₁ : f v - z k ∈ m^1 := Ideal.pow_le_pow_right (by omega : 1 ≤ n+1) hv
      rw [pow_one] at h₁
      simpa only [sub_add_cancel] using m.add_mem h₁ (show z k ∈ m from h.1 k)
    have hm : f u * f v - z j * z k ∈ m^(n+1+1) := by
      rw [show f u * f v - z j * z k =
        (f u-z j)*f v + (f v-z k)*z j by ring,pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hu hf) (Ideal.mul_mem_mul hv (h.1 j))
    refine ⟨a+c • (u*v),?_⟩
    rw [he,map_add,map_smul,map_mul,add_sub_add_left_eq_sub,← smul_sub,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hm

def Generates (f : A →ₐ[K] C) (z : I → C) : Prop :=
  ∀ Q : C → Prop, (∀ a, Q (f a)) → (∀ i, Q (z i)) →
    (∀ x y, Q x → Q y → Q (x+y)) → (∀ x y, Q x → Q y → Q (x*y)) → ∀ x, Q x

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem QuadraticData.approx (h : QuadraticData f p z) (hg : Generates f z) : Approx f p := by
  intro n
  apply hg (fun x => ∃ a, f a - x ∈ (RingHom.ker p)^(n+1))
  · intro a
    exact ⟨a,by rw [sub_self]; exact Ideal.zero_mem _⟩
  · exact h.approximate n
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ ha hb⟩
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨a*b,?_⟩
  rw [map_mul,show f a * f b - x*y = (f a-x)*f b + x*(f b-y) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

variable [CharP C 2]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Generates.squares (hg : Generates f z) (hs : ∀ i, (z i)^2 ∈ f.range) :
    ∀ x : C, x^2 ∈ f.range := by
  apply hg (fun x => x^2 ∈ f.range) _ hs
  · intro x y hx hy
    rw [_root_.add_sq,show (2 : C) = 0 from by simp,zero_mul,zero_mul,add_zero]
    exact f.range.add_mem hx hy
  · intro x y hx hy
    rw [mul_pow]
    exact f.range.mul_mem hx hy
  intro a
  exact ⟨a^2,map_pow _ _ _⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem push_mem (hs : ∀ x : C, x^2 ∈ f.range) {b : C}
    (h : Push.put 1 b ∈ imageSpan f 1) : b ∈ f.range := by
  suffices h' : (Push.put 1).symm (Push.put 1 b) ∈ f.range by
    rwa [AddEquiv.symm_apply_apply] at h'
  generalize Push.put 1 b = w at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [AddEquiv.symm_apply_apply]
    exact ⟨a,rfl⟩
  | zero => rw [map_zero]; exact f.range.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact f.range.add_mem hx hy
  | smul c x _ hx =>
    obtain ⟨b,rfl⟩ := (Push.put 1).surjective x
    rw [Push.smul_put,AddEquiv.symm_apply_apply,pow_one]
    rw [AddEquiv.symm_apply_apply] at hx
    exact f.range.mul_mem (hs c) hx

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem QuadraticData.near [Algebra.FiniteType K C] (h : QuadraticData f p z)
    (hg : Generates f z) (hs : ∀ i, (z i)^2 ∈ f.range) :
    ∀ b : C, b ∈ localRange f (p.comp f) := by
  obtain ⟨d,hd,h₁⟩ := (h.approx hg).near 1
  have h₂ := hg.squares hs
  obtain ⟨a,ha⟩ := h₂ d
  change f a = d^2 at ha
  intro b
  refine ⟨a,by rw [AlgHom.comp_apply,ha,map_pow,hd,one_pow]; exact one_ne_zero,?_⟩
  rw [ha]
  exact push_mem h₂ (by simpa only [pow_one] using h₁ b)

end
end PhaseTwo.Span
