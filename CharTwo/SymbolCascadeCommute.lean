import CharTwo.SymbolTwoJetWeight
import CharTwo.CascadeProduct

/-!
# Commutation of the rank-one subgroups in the actual cascade

The two-parameter commutator is constant on both axes. Every
nonconstant term of least total degree would have a forbidden mixed
adjoint weight. This derives all three pointwise commutation laws
directly from the tangent support condition.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {a b : F.P}

namespace Parameter
open TwoJet
variable (p : F.Parameter a) (q : F.Parameter b)

def commutator : G.Point (TwoJet.Ring K) :=
  let u := Point.extend (first K) p.path
  let v := Point.extend (second K) q.path
  u*v*(v*u)⁻¹

theorem sample_commutator (x y : K) :
    sample (p.commutator q) x y = p.u x * q.u y * (q.u y * p.u x)⁻¹ := by
  have hx : Point.extend (test x y) (Point.extend (first K) p.path) = p.u x := by
    apply Point.ext
    apply AlgHom.ext
    intro z
    rw [Point.extend_eval,Point.extend_eval,first_eval,← Point.specializeAt_eval,p.path_at]
  have hy : Point.extend (test x y) (Point.extend (second K) q.path) = q.u y := by
    apply Point.ext
    apply AlgHom.ext
    intro z
    rw [Point.extend_eval,Point.extend_eval,second_eval,← Point.specializeAt_eval,q.path_at]
  simp only [sample,commutator,map_mul,map_inv,hx,hy]

theorem commutator_equivariant : Equivariant F a b (p.commutator q) := by
  intro t x y
  rw [p.sample_commutator,p.sample_commutator]
  change MulAut.conj (F.T.τ t) _ = _
  simp only [map_mul,map_inv,MulAut.conj_apply,p.scales,q.scales]

theorem commutes (hz : ∀ i j : ℕ, 0 < i → 0 < j → ∀ v : G.lie,
    F.T.Weight ((i : ℤ) • a + (j : ℤ) • b) v → v = 0) (x y : K) :
    Commute (p.u x) (q.u y) := by
  have he : p.commutator q = 1 := TwoJet.constant (p.commutator_equivariant q)
    (by intro s; rw [p.sample_commutator,q.zero,mul_one,one_mul,mul_inv_cancel])
    (by intro t; rw [p.sample_commutator,p.zero,one_mul,mul_one,mul_inv_cancel]) hz
  have h := p.sample_commutator q x y
  rw [he,sample,map_one] at h
  exact mul_inv_eq_one.mp h.symm

end Parameter

namespace Data
variable {d : F.Data}

theorem RootSupport.strong (h : d.RootSupport) (p : d.RootGroups) : p.Strong where
  pp i j hn := (p.member i).plus.commutes (p.member j).plus (by
    intro m n hm hn' v hv
    exact h.no_mix i.property j.property (fun e => hn (Subtype.ext e))
      (by omega : (m : ℤ) ≠ 0) (by omega : (n : ℤ) ≠ 0) hv)
  mm i j hn := (p.member i).minus.commutes (p.member j).minus (by
    intro m n hm hn' v hv
    rw [smul_neg,smul_neg,← neg_smul,← neg_smul] at hv
    exact h.no_mix i.property j.property (fun e => hn (Subtype.ext e))
      (by omega : -(m : ℤ) ≠ 0) (by omega : -(n : ℤ) ≠ 0) hv)
  pm i j hn := (p.member i).plus.commutes (p.member j).minus (by
    intro m n hm hn' v hv
    rw [smul_neg,← neg_smul] at hv
    exact h.no_mix i.property j.property (fun e => hn (Subtype.ext e))
      (by omega : (m : ℤ) ≠ 0) (by omega : -(n : ℤ) ≠ 0) hv)

end Data
end
end CharTwo.AffineGroup.Flag
