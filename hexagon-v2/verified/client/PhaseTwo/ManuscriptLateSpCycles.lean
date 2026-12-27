import PhaseTwo.ManuscriptLateSpConeAction

/-! # Proposition 12.1, cycle representatives and their degrees

The coordinates here live in Sym(𝔤*), before passage to either
cohomology or the nullcone. Derive the matrix differential from
the convolution square on the original symplectic group.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Symplectic (value lieIdeal symmetricIdeal)
open Minors (RankRing proj)
open Pf (ordinary)
attribute [local instance] finite
variable [CharP K 2] [Algebra K R]
variable (K n)
open MvPolynomial CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest

def QZ : M n (group K n).Q := tangent (group K n).linearJet * sympJ _ n

theorem QZ_map : (QZ K n).map (group K n).polyD.restrict = coneZ K n := by
  let G := group K n
  have h : (sympJ G.Q n).map G.polyD.restrict = sympJ G.Cone n :=
    transport G.polyD.restrict.toRingHom _
  rw [QZ,Matrix.map_mul,h]
  rfl

theorem QZ_symmetric : (QZ K n).transpose = QZ K n := by
  let G := group K n
  let X := tangent G.linearJet
  let J := sympJ G.Q n
  have hv : DerivesAt (1 : G.Point G.Q) G.linearJet := G.vector_derives (AlgHom.id K G.Q)
  have hx : X.transpose * J = J * X := by
    apply (dual_form K _).mp
    change (identityPlus (tangent G.linearJet)).transpose * _ * identityPlus (tangent G.linearJet) = _
    rw [← tangent_dual hv]
    exact (points K n _ _).property
  have hs : J * J = 1 := square _ _
  have ht : J.transpose = J := transpose _ _
  change (X * J).transpose = X * J
  rw [Matrix.transpose_mul,ht]
  calc
    J * X.transpose = J * (X.transpose * J) * J := by rw [mul_assoc,mul_assoc,hs,mul_one]
    _ = X * J := by rw [hx,← mul_assoc,hs,one_mul]

theorem differential_Z : (QZ K n).map (group K n).polyD.d = QZ K n * sympJ _ n * QZ K n := by
  let G := group K n
  let X := tangent G.linearJet
  let J := sympJ G.Q n
  have hx : X.map G.polyD.d = X * X := by
    rw [show X * X = tangent (G.conv G.linearJet G.linearJet) from (tangent_conv _ _).symm]
    exact Matrix.ext fun i j => G.linearJet_square _
  have he : (X * J).map G.polyD.d = (X.map G.polyD.d) * J := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [J,sympJ,blockAlt,Matrix.of_apply,Matrix.map_apply]
    split <;> simp
  change (X * J).map G.polyD.d = X * J * J * (X * J)
  have hs : J * J = 1 := square _ _
  rw [he,hx,mul_assoc X X J,mul_assoc X J J,hs,mul_one]

theorem QZ_hom (i j : Letter n) : (QZ K n i j).IsHomogeneous 1 := by
  rw [QZ,Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro k _
  have hx : (tangent (group K n).linearJet i k).IsHomogeneous 1 :=
    (group K n).model.linear_hom ((group K n).jetCovector (entry K n i k))
  simp only [sympJ,blockAlt,Matrix.of_apply]
  split
  · rwa [mul_one]
  rw [mul_zero]
  exact isHomogeneous_zero _ _ _

theorem QZ_diag (i : Letter n) : (group K n).polyD.d (QZ K n i i) = 0 := by
  change ((QZ K n).map (group K n).polyD.d) i i = 0
  have he := Minors.form_entry (QZ K n) i i
  rw [QZ_symmetric] at he
  rw [differential_Z,he]
  exact Finset.sum_eq_zero fun k _ => by rw [mul_comm,CharTwo.twice K]

theorem principal_cycle (I : Finset (Letter n)) :
    (group K n).polyD.d (Minors.minor (QZ K n) I I) = 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rw [Minors.minor_empty,ite_eq_left rfl,Derivation.map_one_eq_zero]
    rw [← Finset.insert_erase hi,Pf.principal_step (QZ_symmetric K n) (Finset.notMem_erase _ _),
      map_add,Differential.product,ih _ (Finset.erase_ssubset hi),QZ_diag,
      mul_zero,mul_zero,add_zero,zero_add,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Differential.product,ih _ (Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset _ _) (Finset.erase_ssubset hi)),pow_two,Differential.product,
      CharTwo.twice K,mul_zero,mul_zero,add_zero]

theorem point_cycle (i j : Letter n) :
    (group K n).polyD.d (Pf.pointP (QZ K n) i j) = 0 := by
  rw [Pf.pointP,Matrix.of_apply,map_add,pow_two,Differential.product,CharTwo.twice K,
    Differential.product,QZ_diag,QZ_diag,mul_zero,mul_zero,add_zero,zero_add]

end
end PhaseTwo.ManuscriptLate.Sp
