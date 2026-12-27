import PhaseTwo.ManuscriptEmbeddingLiftLeft

/-!
# The second section condition and the normalized kernel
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

variable {a : F.P} {Z : G.Point K → G.Point K → V}

omit [Algebra.FiniteType K A] in
theorem Pairing.fixed (b : Pairing q ρ r s) (m : ℕ) :
    -d.w₀ (m • ρ) = m • ρ := by
  have hx : -d.w₀ ρ = ρ := by
    have hy := q.sum_opposite
    rw [←b.twice,map_add] at hy
    funext i
    have hz := congrFun hy i
    simp only [Pi.neg_apply,Pi.add_apply] at hz ⊢
    omega
  rw [map_nsmul,←smul_neg,hx]

theorem Extension.left (h : Extension q a (onCell q f) Z) (ha : -d.w₀ a = a)
    (hp : q.parameters.RootSpaces) (hT : ∀ g t, f (g * F.T.τ t) = f g)
    (y : G.Point K) : Section d a (fun g => Z g y) := by
  intro ℓ
  obtain ⟨x,hx⟩ := (h.regular y).coeff ℓ
  refine ⟨x,(induced_iff q.separates).mpr ⟨?_,?_⟩,hx⟩
  · intro t
    apply q.separates
    intro g
    rw [←G.regular_apply,G.regular_right,G.regular_apply,hx,h.torus ha hT,map_smul,map_smul,hx]
  · intro v hv
    apply q.separates
    intro g
    rw [←G.regular_apply,G.regular_right,G.regular_apply,hx,h.lower hp _ _ _ hv,hx]

def diagonal (q : d.SectionData) (r : A) (m : ℕ) (g t : G.Point K) : K :=
  t.eval (G.regularL (g * q.representative.n) (r^m))

omit [Algebra.FiniteType K A] in
theorem Pairing.diagonal_right (b : Pairing q ρ r s) (m : ℕ) (g : G.Point K) :
    Section d (m • ρ) (diagonal q r m g) := by
  intro ℓ
  refine ⟨ℓ 1 • G.regularL (g*q.representative.n) (r^m),Submodule.smul_mem _ _
    (d.inducedSpace_stable _ _ _ (section_pow (b.minor.induced q.separates) m)),fun z => ?_⟩
  rw [map_smul,smul_eq_mul,mul_comm,←smul_eq_mul,←map_smul,smul_eq_mul,mul_one]
  rfl

omit [Algebra.FiniteType K A] in
theorem Extension.constant {e : ℕ} (h : Extension q (index e • ρ) (onCell q f) Z)
    (b : Pairing q ρ r s) (p : V →ₗ[K] W) {z : W} (hp : ∀ g, p (f g) = z)
    (g y : G.Point K) : p (Z g y) = diagonal q r (index e) g y • z := by
  let l : K →ₗ[K] W := (LinearMap.id : K →ₗ[K] K).smulRight z
  refine ((h.right g).map p).compare q ((b.diagonal_right _ g).map l)
    (g*q.representative.n) ?_ y
  intro u hu
  rw [show ∀ c : K, l c = c • z from fun _ => rfl]
  rw [h.value _ _ hu,onCell,hp,diagonal,←G.regular_apply,G.regular_left,
    inv_mul_cancel_left,G.regular_apply,map_pow,at_upper b.minor u hu,one_pow,one_smul]

end
end PhaseTwo.ManuscriptEmbedding.Lift
