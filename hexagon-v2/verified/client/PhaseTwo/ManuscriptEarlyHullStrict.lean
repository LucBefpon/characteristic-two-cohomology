import PhaseTwo.ManuscriptEarlyHullNatural
import PhaseTwo.ManuscriptEarlyHullGood

/-! # Strict surjectivity and complete rows in the target and kernel, Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    {f : M →ₗ[K] N} (he : Equivariant V Z f) (ho : HighestSurjective d V Z f)
include he ho

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem image_lifts (h : Full d V ⊤) (m : ℤ) :
    Lifts d Z m ⊤ ((d.W V m).map f) := by
  intro i y _ hy u
  obtain ⟨v,hv,rfl⟩ := ho _ _ hy
  obtain ⟨x,_,hx⟩ := h m i v Submodule.mem_top hv u
  exact ⟨f x,⟨x,hx.1,rfl⟩,single_map he hx⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem target_full (h : Full d V ⊤) : Full d Z ⊤ := by
  intro m i y hy htop u
  obtain ⟨x,_,hx⟩ := image_lifts he ho h m i y hy htop u
  exact ⟨x,Submodule.mem_top,hx⟩

include red in
theorem strict_onto (h : Full d V ⊤) (m : ℤ) : (d.W V m).map f = d.W Z m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (d.split V).level_map (d.split Z) f he hx
  suffices H : ∀ n : ℕ, ∀ l : ℤ, l < n → d.W Z l ≤ (d.W V l).map f from
    H (m.toNat+1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [negative red d Z (show l < 0 by omega)]
    exact bot_le
  | succ n ih =>
    intro l hl y hy
    obtain ⟨z,hz,heq⟩ := lift_row red (image_lifts he ho h l)
      (rows red d Z l ⟨y,hy⟩) (fun _ _ => Submodule.mem_top)
    have hp : y - z.val ∈ d.W Z (l-1) := by
      apply (prev_iff (Submodule.sub_mem _ hy z.property)).mpr
      intro i g
      rw [map_sub,← read_rows red i z,heq,read_rows]
      exact sub_self _
    obtain ⟨a,ha,h₁⟩ := ih (l-1) (by omega) hp
    obtain ⟨b,hb,h₂⟩ := hz
    exact ⟨a+b,Submodule.add_mem _ (d.W_mono V (show l-1 ≤ l by omega) ha) hb,
      by rw [map_add,h₁,h₂,sub_add_cancel]⟩

include red in
theorem kernel_full (h : Full d V ⊤) : Full d V f.ker := by
  intro m i v hv htop u
  obtain ⟨x,_,hx⟩ := h m i v Submodule.mem_top htop u
  have hx' := single_map he hx
  have hp : f x ∈ d.W Z (m-1) := by
    apply (prev_iff hx'.1).mpr
    intro j g
    rw [hx'.2,LinearMap.mem_ker.mp hv,smul_zero,ite_self]
  obtain ⟨y,hy,heq⟩ := (strict_onto red he ho h (m-1)).ge hp
  refine ⟨x-y,LinearMap.mem_ker.mpr (by rw [map_sub,heq,sub_self]),
    Submodule.sub_mem _ hx.1 (d.W_mono V (show m-1 ≤ m by omega) hy),fun j g => ?_⟩
  rw [map_sub,hx.2,value_prev hy j g,sub_zero]

end
end PhaseTwo.Manuscript.Hull
