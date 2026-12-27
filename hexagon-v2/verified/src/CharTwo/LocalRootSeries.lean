import CharTwo.CascadeTangent
import CharTwo.LocalRootDimension

/-!
# Weight expansion of the adjoint action of a root subgroup

Every coefficient is a tangent functional. The constant term is the
input, the linear term is its commutator with the root vector, and
the term of degree n has its weight shifted by n copies of the root.
-/

namespace CharTwo.AffineGroup.Flag.Parameter
open CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} {a b : F.P} (p : F.Parameter a) (x : G.lie)

def series : A →ₗ[K] K[X] := G.adj p.path (G.scalarLie K[X] x)

theorem series_derives : DerivesAt (1 : G.Point K[X]) (p.series x) := by
  apply G.adj_derives
  intro u v
  simp only [scalarLie,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Algebra.ofId_apply,
    Point.one_eval,x.property u v,map_add,map_mul]

def term (n : ℕ) : G.lie :=
  ⟨Dual.ofLin G ((lcoeff K n).comp (p.series x)),(p.series_derives x).specialize (lcoeff K n)⟩

theorem term_apply (n : ℕ) (u : A) : (p.term x n).val.lin u = (p.series x u).coeff n := rfl

theorem series_map {B : Type} [CommRing B] [Algebra K B] (f : K[X] →ₐ[K] B) :
    f.toLinearMap.comp (p.series x) =
      G.adj (Point.extend f p.path) (G.scalarLie B x) := by
  rw [series, G.adj_extend]
  have he : f.toLinearMap.comp (G.scalarLie K[X] x) = G.scalarLie B x := by
    ext u
    exact f.commutes _
  rw [he]

variable [CharP K 2]

theorem series_eval (t : K) (u : A) :
    (p.series x u).eval t = (localAd (p.u t) x).val.lin u := by
  have he := p.series_map x (Arc.atScalar K t)
  change _ = G.adj (Point.specializeAt t p.path) _ at he
  rw [p.path_at] at he
  have hf := LinearMap.congr_fun he u
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Arc.atScalar_eval,
    Algebra.algebraMap_self_apply] at hf
  rw [hf,localAd,p.involution]
  exact LinearMap.congr_fun (G.adj_base (p.u t) x.val.lin) u

theorem term_zero : p.term x 0 = x := by
  apply Subtype.ext
  apply Dual.ext
  intro u
  rw [term_apply,coeff_zero_eq_eval_zero,series_eval,p.zero,localAd_one]

theorem term_weight {x : G.lie} (hx : F.T.Weight b x) (n : ℕ) :
    F.T.Weight (b + (n : ℤ) • a) (p.term x n) := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro u
  let g := F.T.τ t
  have he : p.series x ((conjugate g⁻¹).pull u) =
      C (character b t : K) * (p.series x u).comp (C (character a t : K)*X) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,series_eval,series_eval]
    change (localAd g (localAd (p.u z) x)).val.lin u =
      (character b t : K) * (localAd (p.u _) x).val.lin u
    have hg : g * p.u z = p.u ((character a t : K)*z) * g := by
      rw [← p.scales]
      change g * p.u z = g * p.u z * g⁻¹ * g
      rw [inv_mul_cancel_right]
    rw [← localAd_mul,hg,localAd_mul,hx t,map_smul]
    rfl
  change (p.series x ((conjugate g⁻¹).pull u)).coeff n =
    (character _ t : K) * (p.series x u).coeff n
  rw [he,coeff_C_mul,comp_C_mul_X_coeff,character_add,character_smul,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,mul_comm ((p.series x u).coeff n)]

variable [Algebra.FiniteType K A]

open CharTwo.Local.Jet CharTwo.Symbol.Jets in
theorem term_one : p.term x 1 = G.model.ad x p.vector := by
  let f := cut K (B := K) 3
  let g : G.Point (CoeffRing K) := Point.extend f p.path
  have h₀ : Local.Jet.term G 0 g.eval.toLinearMap = 1 := by
    apply Dual.ext
    intro u
    change component 0 (cut K 3 (p.path.eval u)) = G.ε u
    rw [component_cut,Fin.val_zero,coeff_zero_eq_eval_zero,← Point.specializeAt_eval,
      p.path_at,p.zero,Point.one_eval,Algebra.algebraMap_self_apply]
  have h₁ : Local.Jet.term G 1 g.eval.toLinearMap = p.vector.val := by
    apply Dual.ext
    intro u
    change component 1 (cut K 3 (p.path.eval u)) = _
    rw [component_cut,p.vector_apply]
    rfl
  have he : (p.term x 1).val = Local.Jet.term G 1 (G.adj g (G.scalarLie (CoeffRing K) x)) := by
    rw [show g = _ from rfl,← p.series_map x f]
    apply Dual.ext
    intro u
    change _ = component 1 (cut K 3 (p.series x u))
    rw [component_cut]
    rfl
  apply Subtype.ext
  rw [he,(adj_terms G g h₀ x).2,h₁,G.model_ad]

theorem expansion_large (l : ℕ) : ∃ N : ℕ, l ≤ N ∧ ∀ z : K,
    localAd (p.u z) x = ∑ i ∈ Finset.range N, z^i • p.term x i := by
  let d (j : G.Index) := (p.series x (G.coordLift j)).natDegree
  let N := Finset.univ.sup d + (l+1)
  refine ⟨N,by unfold N; omega,fun z => ?_⟩
  apply G.lieBasis.ext_elem
  intro j
  have hj : d j < N := (Finset.le_sup (f := d) (Finset.mem_univ j)).trans_lt
    (Nat.lt_add_of_pos_right (Nat.succ_pos _))
  rw [← G.coordLift_apply,← series_eval,eval_eq_sum_range' hj,← Module.Basis.coord_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Module.Basis.coord_apply,← G.coordLift_apply,p.term_apply,smul_eq_mul,mul_comm]

theorem expansion : ∃ N : ℕ, 2 ≤ N ∧ ∀ z : K,
    localAd (p.u z) x = ∑ i ∈ Finset.range N, z^i • p.term x i :=
  p.expansion_large x 2

end
end CharTwo.AffineGroup.Flag.Parameter
