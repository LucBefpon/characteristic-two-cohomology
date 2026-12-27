import PhaseTwo.ManuscriptEmbeddingLiftRegular

/-!
# Right torus projection of a regular family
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

variable {u : G.Point K → V}
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem by_dual {x y : V} (h : ∀ ℓ : Module.Dual K V, ℓ x = ℓ y) : x = y :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun ℓ => by
    rw [map_sub,h,sub_self])

def Average (d : F.Data) (f u : G.Point K → V) : Prop :=
  ∀ ℓ : Module.Dual K V, ∀ x : A, (∀ g, g.eval x = ℓ (f g)) →
    ∀ g, g.eval (d.rightSplit.proj 0 x) = ℓ (u g)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem average (sep : G.separating) (d : F.Data) (h : Regular f) :
    ∃ u, Regular u ∧ Average d f u := by
  obtain ⟨S,hS⟩ := h.expand
  refine ⟨fun g => ∑ i ∈ S, g.eval (d.rightSplit.proj 0 i.2) • i.1,
    Regular.of_sum S Prod.fst (fun i => d.rightSplit.proj 0 i.2) (fun _ => rfl),?_⟩
  intro ℓ x hx g
  have he : x = ∑ i ∈ S, ℓ i.1 • i.2 := by
    apply sep
    intro v
    rw [hx,hS,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Average.torus (h : Average d f u) (hf : Regular f) (g : G.Point K)
    (t : TorusPoints K F.rank) : u (g * F.T.τ t) = u g := by
  apply by_dual (K := K)
  intro ℓ
  obtain ⟨x,hx⟩ := hf.coeff ℓ
  rw [←h ℓ x hx,←h ℓ x hx,←G.regular_apply,←G.regular_right,d.right_eig,
    character_zero,Units.val_one,one_smul,G.regular_apply]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Average.constant (h : Average d f u) (p : V →ₗ[K] W) {y : W}
    (hp : ∀ g, p (f g) = y) (g : G.Point K) : p (u g) = y := by
  apply by_dual (K := K)
  intro ℓ
  let a := algebraMap K A (ℓ y)
  have ha (v : G.Point K) : v.eval a = (ℓ.comp p) (f v) := by
    rw [LinearMap.comp_apply,hp]
    exact v.eval.commutes _
  have he : Eigen F 0 a := fun t => by
    rw [character_zero,Units.val_one,one_smul]
    exact (G.rightPull _).commutes _
  have hh := h _ _ ha g
  rw [d.rightSplit.proj_same (d.right_eig_iff.mpr he),ha,LinearMap.comp_apply,
    LinearMap.comp_apply,hp] at hh
  exact hh.symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Average.translate (h : Average d f u) (hf : Regular f) (t : G.Point K)
    (p : Module.End K V) (hp : ∀ g, f (t*g) = p (f g)) (g : G.Point K) :
    u (t*g) = p (u g) := by
  apply by_dual (K := K)
  intro ℓ
  obtain ⟨x,hx⟩ := hf.coeff ℓ
  have ht (v : G.Point K) : v.eval (G.regularL t⁻¹ x) = (ℓ.comp p) (f v) := by
    rw [←G.regular_apply,G.regular_left,inv_inv,G.regular_apply,hx,hp,LinearMap.comp_apply]
  have hh := h _ _ ht g
  rw [← d.rightSplit.natural d.rightSplit (G.regularL t⁻¹)
    (fun s _ a => G.commutesLR _ _ a),←G.regular_apply,G.regular_left,inv_inv,
    G.regular_apply,h _ _ hx,LinearMap.comp_apply] at hh
  exact hh

end
end PhaseTwo.ManuscriptEmbedding.Lift
