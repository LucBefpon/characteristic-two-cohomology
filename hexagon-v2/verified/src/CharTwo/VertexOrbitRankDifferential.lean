import CharTwo.VertexOrbitRankMap
import CharTwo.VertexOrbitPoints
import CharTwo.VertexHaarReverse

/-!
# Linear part of each orbit map at the identity

We compare derivatives with the two restricted Lie operators before
making any choices of coordinates or positive roots.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Local.Jet
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (s : G.Smooth)

theorem coneDifferential_linear (x : G.lie) (hx : G.rsq x = 0) (v : G.lie) (a : A) :
    (G.coneAction s).orbitDifferential (coneEval x hx) v (G.polyD.restrict (G.linearJet a)) =
      (G.model.ad x v).val.lin a := by
  obtain ⟨g,hg,hv⟩ := tangent_jet G s v
  have e := cone_orbit_test s x hx g⁻¹
  rw [inv_inv] at e
  have h := (adj_terms G g hg x).2
  rw [←e,hv,←model_ad] at h
  rw [←h,term_apply,G.vector_apply,AlgHom.comp_apply,AlgHom.comp_apply,Point.inv_eval,
    AlgebraAction.orbitDifferential_inverse,←hv]
  rfl

theorem coneDifferential_ker (x : G.lie) (hx : G.rsq x = 0) :
    LinearMap.ker ((G.coneAction s).orbitDifferential (coneEval x hx)) =
      LinearMap.ker (G.model.ad x) := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply Subtype.ext
    apply Dual.ext
    intro a
    rw [←coneDifferential_linear s x hx v a,h]
    rfl
  intro h
  apply LinearMap.ext
  intro b
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  rw [LinearMap.zero_apply]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]
    change coneEval x hx (((G.coneAction s).deriv v) (algebraMap K G.Cone c)) = 0
    rw [Derivation.map_algebraMap,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    rw [map_mul,AlgebraAction.orbitDifferential_mul,hp,←G.linearJet_coordLift,
      coneDifferential_linear,h]
    change _ * (0 : K) + _ * (0 : K) = 0
    rw [mul_zero,mul_zero,add_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem jetMulBase_zero (g : G.Point (CoeffRing K)) (n : G.Point K)
    (h : term G 1 g.eval.toLinearMap = 0) :
    term G 1 (g * base (CoeffRing K) n).eval.toLinearMap = 0 := by
  have hn : term G 1 (base (CoeffRing K) n).eval.toLinearMap = 0 := by
    apply Dual.ext
    intro a
    change component 1 (algebraMap K (CoeffRing K) (n.eval a)) = 0
    rw [component_scalar, ite_eq_right (by decide)]
  rw [Point.mul_lin,conv_first,h,hn,mul_zero,zero_mul,add_zero]

omit [Algebra.FiniteType K A] in
private theorem jetConjugate (g : G.Point (CoeffRing K)) (n : G.Point K)
    (v : G.lie) (hg : term G 0 g.eval.toLinearMap = 1)
    (hv : term G 1 g.eval.toLinearMap = v.val) :
    term G 1 (g⁻¹ * base (CoeffRing K) n * g * base (CoeffRing K) n⁻¹).eval.toLinearMap =
      (v + localAd n v).val := by
  have a₀ : term G 0 g⁻¹.eval.toLinearMap = 1 := by
    apply Dual.ext
    intro a
    change component 0 (g⁻¹.eval a) = G.ε a
    rw [Point.inv_eval]
    change (term G 0 g.eval.toLinearMap).lin (G.σ a) = _
    rw [hg]
    exact G.counit_inv a
  have a₁ : term G 1 g⁻¹.eval.toLinearMap = v.val := by
    apply Dual.ext
    intro a
    change component 1 (g⁻¹.eval a) = _
    rw [Point.inv_eval]
    change (term G 1 g.eval.toLinearMap).lin (G.σ a) = _
    rw [hv,Cartier.tangent_inv]
  have b₀ : term G 0 ((conjugate n⁻¹).point g).eval.toLinearMap = 1 := by
    apply Dual.ext
    intro a
    change (term G 0 g.eval.toLinearMap).lin ((conjugate n⁻¹).pull a) = _
    rw [hg]
    exact (conjugate n⁻¹).counit a
  have b₁ : term G 1 ((conjugate n⁻¹).point g).eval.toLinearMap = (localAd n v).val := by
    apply Dual.ext
    intro a
    change (term G 1 g.eval.toLinearMap).lin ((conjugate n⁻¹).pull a) = _
    rw [hv]
    rfl
  have e : g⁻¹ * base (CoeffRing K) n * g * base (CoeffRing K) n⁻¹ =
      g⁻¹ * (conjugate n⁻¹).point g := by
    rw [conjugate_point,base_inv,inv_inv,mul_assoc,mul_assoc,mul_assoc]
  rw [e,Point.mul_lin,conv_first,a₀,a₁,b₀,b₁,one_mul,mul_one,add_comm]
  rfl

theorem involutionDifferential_ker (n : G.Point K) (hn : n^2 = 1) :
    LinearMap.ker ((G.involutionAction s).orbitDifferential (involutionEval n hn)) =
      LinearMap.ker (LinearMap.id + localAd n) := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply]
  obtain ⟨g,hg,hv⟩ := tangent_jet G s v
  let q := g⁻¹ * base (CoeffRing K) n * g
  have e := involution_orbit_test n hn s g⁻¹
  rw [inv_inv] at e
  have h (a : A) : (G.involutionAction s).orbitDifferential (involutionEval n hn) v
      (Inversion.restrict G.σ a) = (term G 1 q.eval.toLinearMap).lin a := by
    rw [AlgebraAction.orbitDifferential_inverse,←hv]
    unfold q
    rw [←e]
    rfl
  have d := jetConjugate g n v hg hv
  constructor
  · intro H
    have hq : term G 1 q.eval.toLinearMap = 0 := by
      apply Dual.ext
      intro a
      rw [←h,H]
      rfl
    exact Subtype.ext (d.symm.trans (jetMulBase_zero q n⁻¹ hq))
  intro H
  rw [H] at d
  have hq := jetMulBase_zero (q * base (CoeffRing K) n⁻¹) n d
  rw [base_inv,inv_mul_cancel_right] at hq
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [h,hq]
  rfl

end
end CharTwo.AffineGroup
