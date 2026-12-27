import PhaseTwo.ManuscriptOrbitLieDerivatives
import PhaseTwo.ManuscriptOrbitLieFrame

/-!
# Square-zero and commutativity on the normalization

The square of any one of our derivations is again a derivation.
It vanishes on the coordinate generators, hence also on fractions.
Polarizing the square gives commutation of two lifting directions.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

open CharTwo.AffineGroup.Cartier MvPolynomial

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem field_twice_mul (v : Y.lie) (a b : A) :
    field Y v (field Y v (a*b)) = a * field Y v (field Y v b) + b * field Y v (field Y v a) := by
  rw [field_product,map_add,field_product,field_product,
    mul_comm (field Y v b) (field Y v a),add_add_add_comm,CharTwo.twice K,add_zero]

omit [Algebra.FiniteType K C] in
theorem square_ordinary (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hk : π.tangent (Y.model.ad y.val v) = 0) {a : A} (ha : a ∈ ordinary redY y) :
    field Y v (field Y v a) = 0 := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨p,rfl⟩ := Y.polyD.restrict_surjective b
  change field Y v (field Y v (pull redY y (Y.polyD.restrict p))) = _
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,field_scalar,map_zero]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    rw [map_mul,map_mul,field_twice_mul,hp,mul_zero,add_zero,← Y.linearJet_coordLift,
      Y.linearJet_apply]
    rw [show ∀ f, pull redY y (Y.polyD.restrict (Y.model.linear f)) =
      linearValue redY y f from fun _ => rfl,field_linear redY hπ hk,field_scalar,mul_zero]

omit [Algebra.FiniteType K C] in
theorem square_normal (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (hk : π.tangent (Y.model.ad y.val v) = 0) {a : A} (ha : a ∈ normal redY y) :
    field Y v (field Y v a) = 0 := by
  let := redY.domain
  obtain ⟨c,_,hc,h⟩ := squared_fraction redY ha
  have he := square_ordinary redY hπ hk h
  rw [field_twice_mul,field_sq_zero,map_zero,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)

omit [Algebra.FiniteType K C] in
theorem field_commute (redY : Y.Reductive) (hπ : CentralIsogeny π)
    {u : Y.lie} (hu : π.tangent (Y.model.ad y.val u) = 0)
    (hv : π.tangent (Y.model.ad y.val v) = 0) {a : A} (ha : a ∈ normal redY y) :
    field Y u (field Y v a) = field Y v (field Y u a) := by
  have h := square_normal redY hπ (v := u+v) (y := y) (by
    rw [map_add,map_add,hu,hv,add_zero]) ha
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
    square_normal redY hπ hu ha,square_normal redY hπ hv ha,zero_add,add_zero] at h
  exact add_right_cancel (h.trans (CharTwo.twice K _).symm)

omit [Algebra.FiniteType K C] in
theorem Frame.delta (q : Frame y (minus π F w)) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (i j : Fin q.size) :
    field Y (q.lift i) (linearValue redY y (q.form j)) = if j = i then 1 else 0 := by
  rw [field_linear redY hπ (q.mem i).1,q.dual]
  split <;> simp

end PhaseTwo.ManuscriptOrbit.LieTranslation
