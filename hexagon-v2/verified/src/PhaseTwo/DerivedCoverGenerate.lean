import PhaseTwo.DerivedCoverAlgebra

/-!
# Finite generation from sampled coefficients
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family
variable {X : Type} [Group X]
namespace Realization
variable (D : Realization G I X)

theorem generate (T : Subalgebra K D.ring)
    (hp : ∀ a, D.pull a ∈ T) (he : ∀ i a b, D.e i a b ∈ T)
    (hi : ∀ i a b, D.ei i a b ∈ T) : ∀ z : D.ring, z ∈ T := by
  have h : D.ring ≤ T.map D.ring.val := by
    apply Algebra.adjoin_le
    rintro _ (⟨a,rfl⟩|⟨i,a,b,rfl|rfl⟩)
    · exact ⟨_,hp a,rfl⟩
    · exact ⟨_,he i a b,rfl⟩
    exact ⟨_,hi i a b,rfl⟩
  intro z
  obtain ⟨u,hu,e⟩ := h z.property
  exact (show u = z from Subtype.ext e) ▸ hu

theorem ring_ext {B : Type} [CommRing B] [Algebra K B] {u v : D.ring →ₐ[K] B}
    (hp : ∀ a, u (D.pull a) = v (D.pull a))
    (he : ∀ i a b, u (D.e i a b) = v (D.e i a b))
    (hi : ∀ i a b, u (D.ei i a b) = v (D.ei i a b)) : u = v :=
  AlgHom.ext (D.generate (AlgHom.equalizer u v) hp he hi)

theorem sampled (T : Subalgebra K D.ring) (i : I) (w : X → X) (v : X → X → D.ring)
    (hv : ∀ a b x, eval D.ring x (v a b) = D.c i (a * w x * b))
    (he : ∀ s t, v ((D.frame i).a s) ((D.frame i).b t) ∈ T) (a b : X) : v a b ∈ T := by
  let F := D.frame i
  have hl (j : Fin F.size) : v a (F.b j) ∈ T := by
    have h : v a (F.b j) =
        ∑ s, ∑ t, (F.e s t * D.c i (a * F.b s)) • v (F.a t) (F.b j) := by
      apply eval_ext
      intro x
      rw [hv,mul_assoc,F.expand,map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul,smul_eq_mul,hv,mul_assoc (F.a t)]
      ac_rfl
    rw [h]
    exact T.sum_mem fun s _ => T.sum_mem fun t _ => T.smul_mem (he t j) _
  have h : v a b =
      ∑ s, ∑ t, (F.e s t * D.c i (F.a t * b)) • v a (F.b s) := by
    apply eval_ext
    intro x
    rw [hv,F.expand,map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul,smul_eq_mul,hv]
  rw [h]
  exact T.sum_mem fun s _ => T.sum_mem fun _ _ => T.smul_mem (hl s) _

abbrev Indices := Σ i : I, Fin (D.frame i).size × Fin (D.frame i).size

def samples : Set D.ring :=
  Set.range (fun j : D.Indices => D.e j.1 ((D.frame j.1).a j.2.1) ((D.frame j.1).b j.2.2)) ∪
  Set.range (fun j : D.Indices => D.ei j.1 ((D.frame j.1).a j.2.1) ((D.frame j.1).b j.2.2))

theorem samples_finite [Finite I] : D.samples.Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem samples_generate (T : Subalgebra K D.ring)
    (hp : ∀ a, D.pull a ∈ T) (hs : D.samples ⊆ T) : ∀ z : D.ring, z ∈ T := by
  apply D.generate T hp
  · exact fun i => D.sampled T i id (D.e i) (fun _ _ _ => rfl)
      (fun s t => hs (Or.inl ⟨⟨i,s,t⟩,rfl⟩))
  exact fun i => D.sampled T i (·⁻¹) (D.ei i) (fun _ _ _ => rfl)
    (fun s t => hs (Or.inr ⟨⟨i,s,t⟩,rfl⟩))

end Realization
end
end PhaseTwo.DerivedCover

