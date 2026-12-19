import CharTwo.VertexMatrixConeJets

/-!
# Tangent matrices detected by points over dual numbers

The differential of any representation faithful on test algebras is
injective. For a closed immersion in GL, its image consists exactly of
solutions of the linearized defining equations at the identity.
-/
namespace CharTwo.AffineGroup
open Symbol.Jets DualTest
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

def tangentVectors (G : AffineGroup K A) (S : Type) [CommRing S] [Algebra K S] :
    Submodule S (A →ₗ[K] S) where
  carrier := {v | DerivesAt (1 : G.Point S) v}
  zero_mem' := by intro a b; simp
  add_mem' := by
    intro v w hv hw a b
    rw [LinearMap.add_apply,hv a b,hw a b,LinearMap.add_apply,LinearMap.add_apply,
      mul_add,mul_add,add_add_add_comm]
  smul_mem' := by
    intro c v hv a b
    simp only [LinearMap.smul_apply,smul_eq_mul,hv a b]
    ring

theorem mem_tangentVectors (v : A →ₗ[K] S) :
    v ∈ G.tangentVectors S ↔ DerivesAt (1 : G.Point S) v := Iff.rfl

theorem dualTest_ext {u v : Trunc S 2} (h₀ : origin K S u = origin K S v)
    (h₁ : DualTest.slope K S u = DualTest.slope K S v) : u = v := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) 2 u
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) 2 v
  rw [DualTest.origin_cut,DualTest.origin_cut] at h₀
  rw [slope_cut,slope_cut] at h₁
  apply cut_eq_iff.mpr
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [Polynomial.coeff_sub]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [h₀,sub_self]
  rw [h₁,sub_self]

/-- From derivations at 1 to the kernel on dual-number points. -/
def dualTangent (G : AffineGroup K A) (S : Type) [CommRing S] [Algebra K S] :
    G.tangentVectors S ≃ {x : G.Point (Trunc S 2) // Point.extend (origin K S) x = 1} where
  toFun v := ⟨DualTest.point v.property,point_origin v.property⟩
  invFun x := ⟨(DualTest.slope K S).comp x.val.eval.toLinearMap,by
    have hx := slope_derives x.val
    rw [x.property] at hx
    exact hx⟩
  left_inv v := Subtype.ext (point_slope v.property)
  right_inv x := by
    apply Subtype.ext
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply dualTest_ext (K := K)
    · exact congrArg (fun g : G.Point S => g.eval a) ((point_origin _).trans x.property.symm)
    exact LinearMap.congr_fun (point_slope _) a

namespace Representation
variable (V : G.Representation M) (b : Module.Basis ι K M)

/-- Differential of the matrix morphism on S-valued tangent vectors. -/
def tangentMatrix (S : Type) [CommRing S] [Algebra K S] :
    G.tangentVectors S →ₗ[S] Matrix ι ι S where
  toFun v := V.matrixOf b v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangentMatrix_val (v : G.tangentVectors S) :
    V.tangentMatrix b S v = V.matrixOf b v.val := rfl

def tangentImage (S : Type) [CommRing S] [Algebra K S] : Submodule S (Matrix ι ι S) :=
  (V.tangentMatrix b S).range

theorem mem_tangentImage (m : Matrix ι ι S) :
    m ∈ V.tangentImage b S ↔
      ∃ v : A →ₗ[K] S, DerivesAt (1 : G.Point S) v ∧ V.matrixOf b v = m := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨⟨v,hv⟩,rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem pointMatrix_dual {v : A →ₗ[K] S} (h : DerivesAt (1 : G.Point S) v) :
    V.pointMatrix b (Trunc S 2) (DualTest.point h) = identityPlus (V.matrixOf b v) := by
  apply Matrix.ext
  intro i j
  rw [pointMatrix_apply,identityPlus_apply (K := K),matrixOf_apply]
  change cut K 2 ((direction h).first (V.entry b i j)) = _
  rw [Symbol.Direction.first,V.entry_counit b]
  simp only [Matrix.one_apply,apply_ite (algebraMap K S),map_zero,map_one]
  rfl

namespace FaithfulOnTests
variable {V} (h : V.FaithfulOnTests)
include h

omit [DecidableEq ι] in
theorem tangent_ext {v w : A →ₗ[K] S} (hv : DerivesAt (1 : G.Point S) v)
    (hw : DerivesAt (1 : G.Point S) w) (e : V.matrixOf b v = V.matrixOf b w) : v = w := by
  classical
  have he : DualTest.point hv = DualTest.point hw := by
    apply h.point_injective b
    rw [pointMatrix_dual,pointMatrix_dual,e]
  exact (point_slope hv).symm.trans ((congrArg (fun x : G.Point (Trunc S 2) =>
    (DualTest.slope K S).comp x.eval.toLinearMap) he).trans (point_slope hw))

omit [DecidableEq ι] in
theorem tangent_injective : Function.Injective (V.tangentMatrix b S) :=
  fun v w e => Subtype.ext (h.tangent_ext b v.property w.property e)

theorem dual_criterion (m : Matrix ι ι S) :
    m ∈ V.tangentImage b S ↔
      ∃ g : G.Point (Trunc S 2), V.pointMatrix b _ g = identityPlus m := by
  rw [mem_tangentImage]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,V.pointMatrix_dual b hv⟩
  rintro ⟨g,hg⟩
  have ho : Point.extend (origin K S) g = 1 := by
    apply h.point_injective b
    rw [pointMatrix_extend,hg,origin_identityPlus,map_one]
  have hd := slope_derives g
  rw [ho] at hd
  refine ⟨_,hd,?_⟩
  rw [matrixOf_comp]
  change (V.pointMatrix b _ g).map _ = _
  rw [hg,slope_identityPlus]

end FaithfulOnTests

theorem ClosedInGL.tangent_equations {V : G.Representation M} {b : Module.Basis ι K M}
    (h : V.ClosedInGL b) (m : Matrix ι ι S) :
    m ∈ V.tangentImage b S ↔ RingHom.ker (V.glCoordinates b).toRingHom ≤
      RingHom.ker (evalGL (K := K) (identityPlus m) (identityPlus (-m))).toRingHom := by
  rw [h.faithful.dual_criterion b,←h.equations]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,hg,by rw [pointMatrix_inv,hg,identityPlus_inv]⟩
  rintro ⟨g,hg,_⟩
  exact ⟨g,hg⟩

end Representation
end
end CharTwo.AffineGroup
