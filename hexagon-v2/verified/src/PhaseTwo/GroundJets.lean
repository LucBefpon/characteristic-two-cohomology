import AstraSprint.Lines

/-!
# Low terms of pullback by an integration isomorphism

The coefficient of degree q on the line through x is evaluation at x
of the degree q component on the cone. Only the line condition on the
point map enters the determination of the initial two terms.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

open Polynomial
variable [IsAlgClosed K]

theorem cone_ext {y z : G.Cone}
    (h : ∀ x : Null G, coneEval x.val x.property y = coneEval x.val x.property z) :
    y = z := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  have ha : y - z ∈ (⊥ : Ideal G.Cone).radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro f _
    obtain ⟨x,hx,rfl⟩ := exists_coneEval_of_algHom G f
    rw [map_sub,h ⟨x,hx⟩,sub_self]
  let : IsReduced G.Cone := G.polyD.cone_reduced
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ha)

theorem coeff_projection (x : Null G) (y : G.Cone) (p : K[X])
    (hp : ∀ t : Kˣ, p.eval (t : K) =
      coneEval (scale x t).val (scale x t).property y) (q : ℕ) :
    p.coeff q = coneEval x.val x.property (coneProj G q y) := by
  obtain ⟨n,hn⟩ := coneProj_decompose G y
  let b (r : ℕ) := coneEval x.val x.property (coneProj G r y)
  have he : p = ∑ r ∈ Finset.range n, monomial r (b r) := by
    apply poly_units_ext
    intro t
    rw [hp,eval_finsetSum]
    conv_lhs => rw [← hn, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change coneEval ((t : K) • x.val) _ (coneProj G r y) = _
    rw [coneEval_smul,coneDilation_coneDegree G t (coneProj_mem_coneDegree G r y),
      map_smul,smul_eq_mul,eval_monomial,mul_comm]
  rw [he,finsetSum_coeff]
  conv_rhs => rw [← hn]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_monomial,coneProj_on_coneDegree G q r (coneProj_mem_coneDegree G r y)]
  by_cases hr : q = r
  · subst r
    simp only [ite_true,b,Finsupp.single_eq_same]
  rw [ite_eq_right hr,Finsupp.single_eq_of_ne hr,map_zero]

def Realizes (red : G.Reductive) (φ : G.Involutions ≃ₐ[K] G.Cone) : Prop :=
  ∀ x : Null G, involutionEval (expPoint red x).val (expPoint red x).property =
    (coneEval x.val x.property).comp φ.toAlgHom

variable {red : G.Reductive} {φ : G.Involutions ≃ₐ[K] G.Cone}

theorem jet_terms (hφ : Realizes red φ) (a : A) :
    coneProj G 0 (φ (Inversion.restrict G.σ a)) = algebraMap K G.Cone (G.ε a) ∧
    coneProj G 1 (φ (Inversion.restrict G.σ a)) = G.polyD.restrict (G.linearJet a) := by
  have h (x : Null G) :
      coneEval x.val x.property (coneProj G 0 (φ (Inversion.restrict G.σ a))) = G.ε a ∧
      coneEval x.val x.property (coneProj G 1 (φ (Inversion.restrict G.σ a))) =
        x.val.val.lin a := by
    obtain ⟨p,h₁,hp⟩ := regular_with_derivative red x a
    have hc := coeff_projection x (φ (Inversion.restrict G.σ a)) p (fun t => by
      rw [hp,line,← involutionEval_restrict _ (expPoint red (scale x t)).property,hφ]
      rfl)
    rw [← hc,← hc,h₁,coeff_zero_eq_eval_zero,hp,line_zero]
    exact ⟨rfl,rfl⟩
  constructor
  · apply cone_ext
    intro x
    rw [AlgHom.commutes,Algebra.algebraMap_self_apply]
    exact (h x).1
  apply cone_ext
  intro x
  rw [coneEval_poly,G.linearJet_apply,Restricted.atVector_linear]
  exact (h x).2

end
end PhaseTwo.Ground
