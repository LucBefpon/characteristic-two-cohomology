import PhaseTwo.ManuscriptPicardDerivative
import PhaseTwo.ManuscriptPicardOrbit

/-!
# Moving along an orbit curve

We use a torus orbit curve whose image in the ordinary closure
extends to the line in the squared parameter. Every regular-square
function then gives a polynomial on the original parameter. This
makes the differential test applicable to factors upstairs.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

set_option synthInstance.maxHeartbeats 180000

open CharTwo.Symbol.RationalPath _root_.PhaseTwo.ManuscriptStabilizer

variable {P : Kˣ →* G.Point K} {w' : G.lie}

theorem square_poly (p : K[X]) :
    ∃ q : K[X], ∀ a : K, p.eval (a^2) = (q.eval a)^2 := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    exact ⟨C b,fun a => by rw [eval_C,eval_C,hb]⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,fun t => by rw [eval_add,hr,hs,eval_add,CharTwo.add_sq]⟩
  | monomial n c ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r*X,fun t => ?_⟩
    rw [pow_succ (X : K[X]) n,← mul_assoc,eval_mul,hr,eval_X,eval_mul,eval_X,mul_pow]

structure Motion (red : G.Reductive) (x : Null G) (P : Kˣ →* G.Point K) (w' : G.lie) : Prop where
  tangent : HasVelocity (fun t => P (unitLine 1 t)) w'
  fixed : localAd (expPoint red x).val w' = w'
  curve : ∀ (g : G.Point K) (b : G.Involutions), ∃ p : K[X],
    ∀ z : Kˣ, (g*P z).eval (groupPull red x b) = p.eval (z.val^2)

namespace Motion

variable (m : Motion red x P w') (g : G.Point K)

include m in
theorem polynomial {a : A} (ha : RegularSquare red x a) :
    ∃ q : K[X], ∀ z : Kˣ, q.eval z.val = (g*P z).eval a := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨p,hp⟩ := m.curve g b
  obtain ⟨q,hq⟩ := square_poly p
  refine ⟨q,fun z => ?_⟩
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,← hq,← hp,hb,map_pow]

include m in
theorem evaluate :
    ∃ f : orbit_normal red x →+* K[X], ∀ (a : orbit_normal red x) (z : Kˣ),
      (f a).eval z.val = (g*P z).eval a.val ∧ derivative (f a) = 0 := by
  have hs (a : orbit_normal red x) : RegularSquare red x a.val := by
    obtain ⟨b,hb⟩ := (group_normalization red x).squares a
    obtain ⟨c,rfl⟩ := (group_model red x).onto b
    refine ⟨c,?_⟩
    rw [← pulled]
    exact congrArg Subtype.val hb
  choose f hf using fun a => m.polynomial g (hs a)
  let F : orbit_normal red x →+* K[X] :=
    { toFun := f
      map_zero' := poly_units_ext fun t => by rw [hf,Subalgebra.coe_zero,map_zero,eval_zero]
      map_one' := poly_units_ext fun t => by rw [hf,Subalgebra.coe_one,map_one,eval_one]
      map_add' a b := poly_units_ext fun t => by rw [hf,Subalgebra.coe_add,map_add,eval_add,hf,hf]
      map_mul' a b := poly_units_ext fun t => by rw [hf,Subalgebra.coe_mul,map_mul,eval_mul,hf,hf] }
  refine ⟨F,fun a z => ⟨hf a z,poly_units_ext fun t => ?_⟩⟩
  have h₁ : Cartier.field G w' a.val = 0 := by
    apply a.property.2
    rw [model_differential red.smooth (group_model red x),atE,involution_kernel]
    exact m.fixed
  have he := velocity (G.separating_of_smooth red.smooth) m.tangent g a.val (f a) (hf a) t
  rw [h₁,map_zero] at he
  rw [eval_zero]
  exact (mul_eq_zero.mp he.symm).resolve_left t.ne_zero

variable {I J : Submodule R L} {u : I → A} {v : J → A}

include m in
omit [Algebra K R] in
theorem kill (h : I*J = 1) (ι : R →+* orbit_normal red x)
    (hu : ∀ i, RegularSquare red x (u i)) (hv : ∀ j, RegularSquare red x (v j))
    (hs : ∀ i j, (ι (pair h i j)).val = u i * v j) :
    (∀ i, Cartier.field G w' (u i) = 0) ∧ ∀ j, Cartier.field G w' (v j) = 0 := by
  have aux (g : G.Point K) :
      (∀ i, g.eval (Cartier.field G w' (u i)) = 0) ∧
      (∀ j, g.eval (Cartier.field G w' (v j)) = 0) := by
    obtain ⟨f,hf⟩ := m.evaluate g
    choose r hr using fun i => m.polynomial g (hu i)
    choose s hs' using fun j => m.polynomial g (hv j)
    have he (i j) : (f.comp ι) (pair h i j) = r i * s j := by
      apply poly_units_ext
      intro z
      rw [RingHom.comp_apply,(hf _ z).1,hs,map_mul,eval_mul,hr,hs']
    obtain ⟨h₁,h₂⟩ := flat_derivative h (f.comp ι) r s he (fun i j => (hf _ 1).2)
    have test (a : A) (p : K[X]) (hp : ∀ t : Kˣ, p.eval t.val = (g*P t).eval a)
        (hd : derivative p = 0) : g.eval (Cartier.field G w' a) = 0 := by
      have h' := velocity (G.separating_of_smooth red.smooth) m.tangent g a p hp 1
      rwa [map_one,mul_one,hd,eval_zero,mul_zero] at h'
    exact ⟨fun i => test _ _ (hr i) (h₁ i),fun j => test _ _ (hs' j) (h₂ j)⟩
  have sep := G.separating_of_smooth red.smooth
  exact ⟨fun i => sep (fun g => ((aux g).1 i).trans (map_zero _).symm),
    fun j => sep (fun g => ((aux g).2 j).trans (map_zero _).symm)⟩

end Motion

end PhaseTwo.ManuscriptPicard
