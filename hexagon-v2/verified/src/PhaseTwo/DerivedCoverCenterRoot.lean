import PhaseTwo.DerivedCoverRootSpan

/-!
# Reflection relations on the scheme center
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

open CharTwo.PhaseTwo
variable {R : Type} [CommRing R] [Algebra K R] {r : ℕ}

theorem monomial_test (t : Fin r → Rˣ) (b : CharTwo.Lattice r) :
    (monomials t b).toMul = ∏ i, t i ^ b i := by
  change (∑ i, b i • Additive.ofMul (t i)).toMul = _
  rw [toMul_sum]
  exact Finset.prod_congr rfl fun i _ => toMul_zsmul _ _

variable [Infinite K]

theorem char_test (T : G.Torus r) (t : Fin r → Rˣ) (b : CharTwo.Lattice r) :
    (T.splitMap.hom R t).eval (T.charLift b) = ↑(monomials t b).toMul := by
  have h : T.splitMap.pull (T.charLift b) = AddMonoidAlgebra.single b 1 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← T.splitMap.hom_eval,T.splitMap_ground,T.charLift_eval,SplitMap.eval_single,one_smul]
    rfl
  rw [T.splitMap.hom_eval,h,SplitMap.eval_single,one_smul,monomial_test]

theorem center_root (ha : a ∈ d.roots) {t : Fin F.rank → Rˣ}
    (ht : F.T.splitMap.hom R t ∈ Subgroup.center (G.Point R)) :
    (2:ℤ) • monomials t a = 0 := by
  let T := F.T
  let b := T.charLift a
  obtain ⟨hp,n,hn⟩ := d.reflection a ha
  let c := ((base A n)⁻¹ * G.generic * base A n).eval b
  have hc {S : Type} [CommRing S] [Algebra K S] (x : G.Point S) :
      x.eval c = ((base S n)⁻¹ * x * base S n).eval b := by
    change (Point.extend x.eval ((base A n)⁻¹ * G.generic * base A n)).eval b = _
    rw [map_mul,map_mul,map_inv,extend_base,extend_generic]
  have hb : T.splitMap.pull c * T.splitMap.pull b = 1 := by
    apply SplitMap.laurent_ext
    intro u
    rw [map_mul,map_one,← T.splitMap.hom_eval,← T.splitMap.hom_eval,T.splitMap_ground,hc]
    change (n⁻¹ * F.T.τ u * n).eval (F.T.charLift a) *
      (F.T.τ u).eval (F.T.charLift a) = 1
    rw [hn,F.T.charLift_eval,F.T.charLift_eval,character_mul,character_inv,character_pair,hp,
      ← Units.val_mul,show (2 : ℤ) = 1+1 from rfl,zpow_add,zpow_one,mul_inv_rev,
      ← mul_assoc,mul_inv_cancel,one_mul,inv_mul_cancel,Units.val_one]
  let x := T.splitMap.hom R t
  have hx : x.eval c = x.eval b := by
    rw [hc,Subgroup.mem_center_iff.mp ht,mul_assoc,inv_mul_cancel,mul_one]
  have he : x.eval b * x.eval b = 1 := by
    conv_lhs => lhs; rw [← hx]
    change (T.splitMap.hom R t).eval c * (T.splitMap.hom R t).eval b = _
    rw [T.splitMap.hom_eval,T.splitMap.hom_eval,← map_mul,hb,map_one]
  rw [show x = _ from rfl,show b = _ from rfl,char_test] at he
  apply Additive.toMul.injective
  rw [toMul_zsmul,show (2 : ℤ) = 1+1 from rfl,zpow_add,zpow_one]
  exact Units.ext he

end
end PhaseTwo.DerivedCover

