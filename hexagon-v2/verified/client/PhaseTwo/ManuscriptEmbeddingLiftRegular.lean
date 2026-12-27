import PhaseTwo.ManuscriptEmbeddingLiftChange

/-!
# Regular vector-valued functions for the flag argument
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open CharTwo.Bar.FiniteGroup
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

def Regular (f : G.Point K → V) : Prop :=
  ∃ t : V ⊗[K] A, ∀ g, f g = slice g.eval.toLinearMap t

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.expand (h : Regular f) :
    ∃ S : Finset (V × A), ∀ g, f g = ∑ i ∈ S, g.eval i.2 • i.1 := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨S,hs⟩ := TensorProduct.exists_finset t
  refine ⟨S,fun g => ?_⟩
  rw [ht,hs,map_sum]
  exact Finset.sum_congr rfl fun i _ => slice_simple ..

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.of_sum {ι : Type} (S : Finset ι) (x : ι → V) (a : ι → A)
    (h : ∀ g, f g = ∑ i ∈ S, g.eval (a i) • x i) : Regular f := by
  refine ⟨∑ i ∈ S, x i ⊗ₜ[K] a i,fun g => ?_⟩
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => (slice_simple g.eval.toLinearMap (x i) (a i)).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.sum {ι : Type} (S : Finset ι) (a : ι → G.Point K → V)
    (h : ∀ i, Regular (a i)) : Regular (fun g => ∑ i ∈ S, a i g) := by
  choose t ht using h
  exact ⟨∑ i ∈ S, t i,fun g => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => ht i g⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.coeff (h : Regular f) (ℓ : Module.Dual K V) :
    ∃ x : A, ∀ g, g.eval x = ℓ (f g) := by
  obtain ⟨S,hS⟩ := h.expand
  refine ⟨∑ i ∈ S, ℓ i.1 • i.2,fun g => ?_⟩
  rw [hS,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.map (h : Regular f) (p : V →ₗ[K] W) :
    Regular (fun g => p (f g)) := by
  obtain ⟨S,hS⟩ := h.expand
  refine Regular.of_sum S (fun i => p i.1) Prod.snd (fun g => ?_)
  rw [hS,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul ..

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.orbit (X : G.Representation V) (v : V) :
    Regular (fun g => X.onPoints g v) := ⟨X.coact v,fun _ => rfl⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Regular.smul (h : Regular f) (a : A) :
    Regular (fun g => g.eval a • f g) := by
  obtain ⟨S,hS⟩ := h.expand
  refine Regular.of_sum S Prod.fst (fun i => a*i.2) (fun g => ?_)
  rw [hS,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,mul_smul]

end
end PhaseTwo.ManuscriptEmbedding.Lift
