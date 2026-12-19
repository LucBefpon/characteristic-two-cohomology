import CharTwo.LocalJet

/-!
# Second-order coefficient of the adjoint action

The constant and linear terms of conjugating x by a jet with tangent
v are x and [x,v]. Its second coefficient w is primitive. Equating
the quadratic coefficient of the square to zero gives the required
identity between distributions.
-/

namespace CharTwo.Local.Jet
noncomputable section
open AffineGroup Symbol Symbol.Jets
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem tangent_jet (s : G.Smooth) (v : G.lie) :
    ∃ g : G.Point (CoeffRing K), term G 0 g.eval.toLinearMap = 1 ∧
      term G 1 g.eval.toLinearMap = v.val := by
  let D : Direction G K := ⟨v.val.lin, v.property⟩
  obtain ⟨g,hg⟩ := D.jets s 3 (by decide)
  refine ⟨⟨g⟩, ?_, ?_⟩
  · apply Dual.ext
    intro a
    obtain ⟨p,hp⟩ := cut_surjective (K := K) _ (g a)
    change component 0 (g a) = G.ε a
    rw [← hp, component_cut]
    exact (coeff_eq (hg a p hp.symm) (by decide : 0 < 2)).trans (D.first_zero a)
  · apply Dual.ext
    intro a
    obtain ⟨p,hp⟩ := cut_surjective (K := K) _ (g a)
    change component 1 (g a) = v.val.lin a
    rw [← hp, component_cut]
    exact (coeff_eq (hg a p hp.symm) (by decide : 1 < 2)).trans (D.first_one a)

theorem scalar_const (x : G.lie) :
    term G 0 (G.scalarLie (CoeffRing K) x) = x.val := by
  apply Dual.ext
  intro a
  change component 0 (algebraMap K (CoeffRing K) (x.val.lin a)) = _
  rw [component_scalar, Fin.val_zero, ite_eq_left rfl]

theorem scalar_first (x : G.lie) :
    term G 1 (G.scalarLie (CoeffRing K) x) = 0 := by
  apply Dual.ext
  intro a
  change component 1 (algebraMap K (CoeffRing K) (x.val.lin a)) = 0
  rw [component_scalar, ite_eq_right (by decide)]

theorem scalar_derives (x : G.lie) :
    DerivesAt (1 : G.Point (CoeffRing K)) (G.scalarLie (CoeffRing K) x) := by
  intro a b
  simp only [scalarLie, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Algebra.ofId_apply, Point.one_eval, x.property a b, map_add, map_mul]

theorem scalar_sq (x : G.lie) (hx : x.val * x.val = 0) :
    G.conv (G.scalarLie (CoeffRing K) x) (G.scalarLie (CoeffRing K) x) = 0 := by
  have h : G.conv x.val.lin x.val.lin = 0 := congrArg Dual.lin hx
  rw [scalarLie, ← G.conv_extend, h, LinearMap.comp_zero]

theorem adj_relation (g : G.Point (CoeffRing K)) (u : A →ₗ[K] CoeffRing K) :
    G.conv g.eval.toLinearMap (G.adj g u) = G.conv u g.eval.toLinearMap := by
  rw [adj, ← G.conv_assoc, ← G.conv_assoc, ← Point.mul_lin, mul_inv_cancel, G.one_conv]

variable [CharP K 2]

theorem adj_terms (g : G.Point (CoeffRing K)) (hg : term G 0 g.eval.toLinearMap = 1)
    (x : G.lie) :
    term G 0 (G.adj g (G.scalarLie (CoeffRing K) x)) = x.val ∧
      term G 1 (G.adj g (G.scalarLie (CoeffRing K) x)) =
        x.val * term G 1 g.eval.toLinearMap + term G 1 g.eval.toLinearMap * x.val := by
  have h := adj_relation G g (G.scalarLie (CoeffRing K) x)
  have h₀ := congrArg (term G 0) h
  rw [conv_const, conv_const, hg, scalar_const, one_mul, mul_one] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ := congrArg (term G 1) h
  rw [conv_first, conv_first, hg, scalar_const, scalar_first, one_mul, zero_mul,
    add_zero, h₀] at h₁
  apply add_right_cancel (b := term G 1 g.eval.toLinearMap * x.val)
  rw [h₁, add_assoc, twice K, add_zero]

theorem adj_square (s : G.Smooth) (x : G.lie) (hx : x.val * x.val = 0) (v : G.lie) :
    ∃ w : G.lie, (x.val * v.val + v.val * x.val) * (x.val * v.val + v.val * x.val) =
      x.val * w.val + w.val * x.val := by
  obtain ⟨g,hg,hv⟩ := tangent_jet G s v
  let a := G.adj g (G.scalarLie (CoeffRing K) x)
  let w : G.lie := ⟨term G 2 a, (G.adj_derives g (scalar_derives G x)).specialize (component 2)⟩
  have h : G.conv a a = 0 := by
    rw [show a = _ from rfl, G.adj_product, scalar_sq G x hx, G.adj_zero]
  obtain ⟨h₀,h₁⟩ := adj_terms G g hg x
  rw [hv] at h₁
  have h₂ := congrArg (term G 2) h
  rw [conv_second, h₀, h₁, term_zero, add_comm (_ * _) (term G 2 _ * _), ← add_assoc] at h₂
  refine ⟨w, ?_⟩
  exact add_right_cancel ((twice K _).trans h₂.symm)

end
end CharTwo.Local.Jet
