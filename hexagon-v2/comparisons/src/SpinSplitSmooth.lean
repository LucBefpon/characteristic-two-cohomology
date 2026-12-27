import SpinSplitAmbient
import PhaseTwo.ManuscriptLateSpSmooth
import CharTwo.GroupFunctorGeometry

/-!
# Formal smoothness of the split isometry presentation without a group of given type
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open SO (Vec quad polar)
variable [CharP K 2]

/-- The symplectic lift is already available. Its quadratic defect is diagonal.
A second correction by 1 + JD fixes that defect without spoiling the pairing. -/
theorem correct (p : R →ₐ[K] S)
    (hz : ∀ x y, p x = 0 → p y = 0 → x*y = 0)
    (g : Sp.Mat n R) (v : Vec n R)
    (h : ∀ i, p (quad (g.val.col i)) = p (v i ^ 2)) :
    ∃ y : Sp.Mat n R, Sp.Mat.map n p.toRingHom y = Sp.Mat.map n p.toRingHom g ∧
      ∀ i, quad (y.val.col i) = v i ^ 2 := by
  rcases subsingleton_or_nontrivial R with h₀|h₀
  · exact ⟨g,rfl,fun _ => Subsingleton.elim _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let d := fun i => v i ^ 2 - quad (g.val.col i)
  have hd (i) : p (d i) = 0 := by rw [show d i = _ from rfl,map_sub,h,sub_self]
  let D : Sp.M n R := Matrix.diagonal d
  let J := sympJ R n
  let u := p.toRingHom.mapMatrix (m := Letter n)
  have hd' : u D = 0 := by
    ext i j
    change p (if i = j then d i else 0) = 0
    split
    · exact hd i
    exact map_zero _
  have hz' : D * (J * D) = 0 := by
    have ht : u (J * D) = 0 := by rw [map_mul,hd',mul_zero]
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => hz _ _
      (congrArg (fun M : Sp.M n S => M i k) hd') (congrArg (fun M : Sp.M n S => M k j) ht)
  have hj : J*J = 1 := Sp.square R n
  have hw : (1+J*D).transpose * J * (1+J*D) = J := by
    have ht : D.transpose = D := Matrix.diagonal_transpose _
    have ht' : J.transpose = J := Sp.transpose R n
    rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_mul,ht,ht',
      add_mul,one_mul,mul_assoc,hj,mul_one,mul_add,mul_one,add_mul,hz',add_zero,
      ← mul_assoc,hj,one_mul,add_assoc,Sp.twice,add_zero]
  let w : Sp.Mat n R := ⟨1+J*D,hw⟩
  refine ⟨g*w,?_,?_⟩
  · have he : Sp.Mat.map n p.toRingHom w = 1 := by
      apply Subtype.ext
      change u (1+J*D) = (1 : Sp.M n S)
      rw [map_add,map_one,map_mul,hd',mul_zero,add_zero]
    rw [map_mul,he,mul_one]
  intro i
  have hcol : w.val.col i = Pi.single i 1 + d i • J.col i := by
    funext j
    change (1+J*Matrix.diagonal d) j i = _
    rw [Matrix.add_apply,Matrix.one_apply,Matrix.mul_diagonal,Pi.add_apply,Pi.single_apply,
      Pi.smul_apply,smul_eq_mul]
    exact congrArg (_ + ·) (mul_comm (J j i) (d i))
  have hb : polar (g.val.col i) (g.val.mulVec (J.col i)) = 1 := by
    rw [← Matrix.mulVec_single_one,SO.polar_invariant,polar,single_dotProduct,one_mul]
    exact (congrArg (fun M : Sp.M n R => M i i) hj).trans (Matrix.one_apply_eq i)
  have hn : d i ^ 2 = 0 := (sq _).trans (hz _ _ (hd i) (hd i))
  rw [Sp.Mat.mul,Matrix.col_mul_eq_mulVec_col,hcol,Matrix.mulVec_add,Matrix.mulVec_single_one,
    Matrix.mulVec_smul,SO.quad_add,SO.quad_smul,hn,zero_mul,add_zero,SO.polar_symm,SO.polar_smul,
    SO.polar_symm,hb,mul_one]
  exact add_sub_cancel _ _

theorem isometry_lift (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x*y = 0) (x : Isom n alt S) :
    ∃ y : Isom n alt R, Isom.map n alt p y = x := by
  rcases subsingleton_or_nontrivial R with h|h
  · let := hp.subsingleton
    exact ⟨1,Subtype.ext (Subsingleton.elim _ _)⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have he := (equations_test K _).mpr x.property
  let X : Sp.Mat n S := ⟨block x.val,he.symp⟩
  obtain ⟨g,hg⟩ := Sp.lift_matrix p hp hz X
  obtain ⟨v,hv,hv'⟩ : ∃ v : Vec n R, (∀ i, p (v i) = row x.val i) ∧ (alt = true → v = 0) := by
    cases alt
    · choose v hv using fun i => hp (row x.val i)
      exact ⟨v,hv,fun h => by cases h⟩
    exact ⟨0,fun _ => map_zero _,fun _ => rfl⟩
  have hq (i : Letter n) : p (quad (g.val.col i)) = p (v i ^ 2) := by
    rw [map_pow,hv,← AlgHom.coe_toRingHom,SO.quad_map]
    have ha := he.null i
    rw [column] at ha
    have hb : (fun j => p.toRingHom (g.val.col i j)) = (block x.val).col i :=
      congrArg (fun m : Sp.Mat n S => m.val.col i) hg
    refine (congrArg quad hb).trans ?_
    have h₁ := congrArg p (CharTwo.add_self_eq_zero (v i ^ 2))
    rw [map_add,map_pow,hv,map_zero] at h₁
    exact add_right_cancel (ha.trans h₁.symm)
  obtain ⟨y,hy,hq'⟩ := correct p hz g v hq
  refine ⟨⟨_,SO.lift_orthogonal y v hv' hq'⟩,Subtype.ext ?_⟩
  change (SO.lift alt y.val v).map p.toRingHom = x.val
  have hy' : y.val.map p.toRingHom = block x.val := congrArg Subtype.val (hy.trans hg)
  rw [SO.lift_map,hy',show (fun i => p.toRingHom (v i)) = row x.val from funext hv]
  exact recover he.fixed

theorem smooth (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) :
    (ambient K n alt).Smooth :=
  (coordinates K n alt).smooth_iff.mp (fun p hp hz x => isometry_lift p hp hz x)

#print axioms smooth

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
