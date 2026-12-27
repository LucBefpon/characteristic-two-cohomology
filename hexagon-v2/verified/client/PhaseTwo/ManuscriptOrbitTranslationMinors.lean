import PhaseTwo.ManuscriptOrbitExtension
import PhaseTwo.ManuscriptOrbitCentralTorus
import PhaseTwo.ToralOpen
import PhaseTwo.ChartFixed

/-!
# The translating subgroup on the group side of Corollary 8.9

Differences of principal minors detect the fixed lattice on the torus.
These differences vanish on the commutator variety of an open
representative. Their vanishing also holds on arbitrary scheme points.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}

variable [IsAlgClosed K]

def minus (π : Y.Hom G) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P) (R : Type)
    [CommRing R] [Algebra K R] : Subgroup (Y.Point R) :=
  (π.point (R := R)).ker ⊓ (oneSubWTorusScheme w R).map (F.T.splitMap.hom R)

theorem minus_iff (π : Y.Hom G) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P) (z : Y.Point R) :
    z ∈ minus π F w R ↔ π.point z = 1 ∧
      ∃ t ∈ oneSubWTorusScheme w R, F.T.splitMap.hom R t = z := Iff.rfl

variable [CharP K 2] [Algebra.FiniteType K A]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem minor_test {a : F.P} {f : A} (hf : F.Minor a f) (t : Fin F.rank → Rˣ) :
    (F.T.splitMap.hom R t).eval f = ↑(ringCharacter (-a) t) := by
  have h : F.T.splitMap.pull f = AddMonoidAlgebra.single (-a) 1 := by
    apply SplitMap.laurent_ext
    intro u
    rw [← F.T.splitMap.hom_eval,F.T.splitMap_ground,← one_mul (F.T.τ u),
      minor_torus hf,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm,mul_one,
      SplitMap.eval_single,one_smul]
    rfl
  rw [F.T.splitMap.hom_eval,h,SplitMap.eval_single,one_smul]
  rfl

theorem toral_commutator (red : Y.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) {z : Y.Point R} (hz : z ∈ Subgroup.center (Y.Point R))
    (he : ∀ a : A, (∀ x ∈ commutatorSet n, x.eval a = 0) → z.eval a = 0) :
    ∃ t ∈ oneSubWTorusScheme w R, F.T.splitMap.hom R t = z := by
  obtain ⟨t,rfl⟩ := centralizer_torus red F.maximal (x := z)
    (fun _ => (Subgroup.mem_center_iff.mp hz _).symm)
  refine ⟨t,?_,rfl⟩
  intro a ha
  obtain ⟨y,h₁,h₂⟩ := dominant_difference red d a
  have hf := principalMinor_spec red F d _ h₁
  have hg := principalMinor_spec red F d _ h₂
  have hh := he _ (fixed_minors red hn ((invol_iff _).mp hi) ho
    ((mem_fixedLattice _ _).mp ha) h₁ h₂ hf hg)
  rw [map_sub,sub_eq_zero,minor_test hf,minor_test hg,← Units.ext_iff,ringCharacter_neg,
    ringCharacter_neg,inv_inj,ringCharacter_add,mul_eq_right] at hh
  exact hh

theorem commutator_eval (red : Y.Reductive) (n : Y.Point K) (g : Y.Point R)
    {a : A} (ha : ∀ x ∈ commutatorSet n, x.eval a = 0) :
    (conjugated n g * (base R n)⁻¹).eval a = 0 := by
  let b := (conjugated n Y.generic * (base A n)⁻¹).eval a
  have hb {S : Type} [CommRing S] [Algebra K S] (u : Y.Point S) :
      u.eval b = (conjugated n u * (base S n)⁻¹).eval a := by
    change (Point.extend u.eval (conjugated n Y.generic * (base A n)⁻¹)).eval a = _
    rw [map_mul,map_inv,extend_base,conjugated_extend,extend_generic]
  have he : b = 0 := Y.separating_of_smooth red.smooth fun u => by
    rw [hb,map_zero]
    exact ha _ ⟨u,rfl⟩
  rw [← hb,he,map_zero]

end PhaseTwo.ManuscriptOrbit.Translation
