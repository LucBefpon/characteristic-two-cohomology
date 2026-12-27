import CharTwo.VertexCartanHeight

/-!
# From the Cartan algebra to a free presentation of the original cup ring

A basis over the twisted scalars is a basis over the original scalars
since Frobenius on the ground field is bijective. This removes the
twist from the homogeneous free presentation after specialization.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Vertex.Free

open MvPolynomial
variable {σ B K R : Type} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} [Fintype σ]

theorem Presentation.dimension [Fintype B] [IsDomain R] {r : σ → R} {g : B → R}
    (P : Presentation K H d w r g) (b : B) :
    ringKrullDim R = ↑(Fintype.card σ) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  apply finite_embedding_dim (aeval (R := K) r).toRingHom _ P.finite
  intro f t h
  change aeval r f = aeval r t at h
  have he := congrArg (fun z => P.coord b (z*g b)) h
  simpa [P.coord_eval] using he

variable [CharP K 2]

theorem untwist_independent {I : Type} {v : I → Untwist K R} (hv : LinearIndependent K v) :
    LinearIndependent K (fun i => Untwist.val (v i)) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro S c he k hk
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (by decide : 0 < 2)
  have ht : ∑ i ∈ S, a i • v i = 0 := by
    apply (Untwist.of K R).symm.injective
    rw [map_sum,map_zero,← he]
    apply Finset.sum_congr rfl
    intro i _
    change Untwist.val (a i • v i) = _
    rw [Untwist.val_smul,ha]
  rw [← ha k,hv S a ht k hk,zero_pow (by decide : (2 : ℕ) ≠ 0)]

omit [IsAlgClosed K] in
theorem untwist_spanning {I : Type} {v : I → Untwist K R}
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Submodule.span K (Set.range (fun i => Untwist.val (v i))) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro y
  have hs : Untwist.of K R y ∈ Submodule.span K (Set.range v) := by rw [hv];trivial
  change Untwist.val (Untwist.of K R y) ∈ _
  generalize Untwist.of K R y = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Untwist.val_smul]
    exact Submodule.smul_mem _ _ hx

theorem Presentation.original {r : σ → Untwist K R} {g : B → Untwist K R}
    (P : Presentation K (fun q z => H q (Untwist.val z)) d w r g) :
    Presentation K H d w (Untwist.val ∘ r) (Untwist.val ∘ g) :=
  ⟨P.pos,P.bound,P.parameter,P.generator,untwist_independent P.independent,
    untwist_spanning P.spanning⟩

end Vertex.Free

namespace AffineGroup.Flag.Data.CohomologicalComparison

open Vertex
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {s : G.Smooth} (hc : d.CohomologicalComparison s)

include hc in
theorem presentation (h : G.Reductive) {σ B : Type} [Fintype σ] [Fintype B]
    {n : ℕ} {w : B → ℕ} {r : σ → d.Cartan} {g : B → d.Cartan}
    (P : Free.Presentation K d.degreePart n w r g) :
    ∃ (u : σ → G.H) (v : B → G.H),
      Free.Presentation K (fun q z => z ∈ G.cupDegree q) n w u v := by
  let := d.cartan_domain h
  obtain ⟨E⟩ := hc.associated
  let T := E.split d.cartanDegreeGrading G.untwistGrading
  obtain ⟨u,v,Q⟩ := T.presentation d.cartanDegreeGrading G.untwistGrading P
  exact ⟨_,_,Free.Presentation.original Q⟩

include hc in
theorem symmetric_basis [Algebra.FiniteType K d.Cartan] (h : G.Reductive)
    (hex : d.Expansion) (hp : Free.RegularPairing K d.degreePart) :
    ∃ (n : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
      (w : B → ℕ) (u : σ → G.H) (v : B → G.H),
      Free.Presentation K (fun q z => z ∈ G.cupDegree q) n w u v ∧
        ringKrullDim d.Cartan = ↑(Fintype.card σ) ∧
        ∃ (b : B) (τ : B ≃ B), w b = (n-1)*Fintype.card σ ∧ ∀ j, w j + w (τ j) = w b := by
  let := d.cartan_domain h
  obtain ⟨n,σ,B,hσ,hB,w,r,g,P,b,τ,he,ht⟩ := Free.exact_presentation d.cartanDegreeGrading
    (hex.degree_connected (hc.finite_sections 0)) hp
  obtain ⟨u,v,Q⟩ := hc.presentation h P
  exact ⟨n,σ,B,hσ,hB,w,u,v,Q,P.dimension b,b,τ,he,ht⟩

end AffineGroup.Flag.Data.CohomologicalComparison
end CharTwo
