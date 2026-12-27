import TFBridgeAxis
import SpinCliffordAxes

/-!
# The coordinate in the original vector-model flag

The release marks the kernel by the last short coroot in type B, and by
the sum of the two end coroots in type D. Move this cocharacter to any
coordinate and compare the markings on every test ring.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open Orthogonal Clifford CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {n r : ℕ} {alt : Bool} (c : Diagram d n alt)

/-- A preimage of twice the i-th coordinate, for the very same vector weights. -/
theorem twice_coordinate (i : Fin n) :
    ∃ y : F.Y, (∀ j, Lattice.pair (c.u j) y = if j = i then 2 else 0) ∧
      Lattice.pair c.character y = 1 := by
  have ht (k : Fin n) : ∃ y : F.Y,
      ∀ j, Lattice.pair (c.u j) y = if j = k then 2 else 0 := by
    refine down_all (P := fun k => ∃ y : F.Y,
      ∀ j, Lattice.pair (c.u j) y = if j = k then 2 else 0) c.size ?_ ?_ k
    · cases alt
      · exact ⟨d.coroot c.endNode.val,(c.B rfl).endPair⟩
      refine ⟨d.coroot c.endNode.val - d.coroot (c.s (prev c.size)).val,fun j => ?_⟩
      rw [pair_sub,Diagram.endNode,(c.D rfl).endPair,c.eval _ _ (prev_last c.size)]
      split_ifs <;> omega
    rintro j k hjk ⟨y,hy⟩
    refine ⟨y + (2 : ℤ) • d.coroot (c.s j).val,fun l => ?_⟩
    rw [pair_add,hy,pair_smul,c.eval j k hjk]
    split_ifs <;> omega
  obtain ⟨y,hy⟩ := ht i
  have e := congrArg (fun b => Lattice.pair b y) c.twice_character
  simp only [add_pair,sum_pair,hy,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e
  exact ⟨y,hy,by omega⟩

/-- Equality of the restrictions of the two integral cocharacters on μ₂. -/
theorem same_mark {i : Fin n} {y : F.Y}
    (hy : ∀ j, Lattice.pair (c.u j) y = if j = i then 2 else 0)
    (hc : Lattice.pair c.character y = 1)
    {S : Type} [CommRing S] (u : Sˣ) (hu : u^2 = 1) :
    (fun k => u ^ y k) = c.axisPoint u := by
  let t : Fin F.rank → Sˣ := fun k => u ^ y k
  have hv (j : Fin n) : monomials t (c.u j) = 0 := by
    apply Additive.toMul.injective
    change (monomials t (c.u j)).toMul = 1
    rw [monomial_test]
    change ringCharacter (c.u j) (fun k => u ^ y k) = 1
    rw [eval_cochar,hy]
    split
    · exact hu
    exact zpow_zero u
  obtain ⟨z,_,hz⟩ := c.classify t hv
  have e : z = u := by
    rw [← c.spin_eval z,hz,monomial_test]
    change ringCharacter c.character (fun k => u ^ y k) = u
    rw [eval_cochar,hc,zpow_one]
  exact hz.symm.trans (congrArg c.axisPoint e)

/-- It suffices to match the signs on the vector weights. They determine
the pairing on the half-sum as well, since the pairing takes values in ℤ. -/
theorem negative_coordinate {i : Fin n} {y : F.Y}
    (hy : ∀ j, Lattice.pair (c.u j) y = if j = i then 2 else 0)
    (w : F.P ≃ₗ[ℤ] F.P)
    (signs : ∀ j, w (c.u j) = if j.val < r then -c.u j else c.u j)
    (hi : i.val < r) :
    ∀ b, Lattice.pair (w b) y = -Lattice.pair b y := by
  let f : F.P →ₗ[ℤ] ℤ := {
    toFun b := Lattice.pair b y
    map_add' b b' := add_pair b b' y
    map_smul' z b := smul_pair z b y }
  let g := f.comp w.toLinearMap
  have hu (j : Fin n) : g (c.u j) = (-f) (c.u j) := by
    change Lattice.pair (w (c.u j)) y = -Lattice.pair (c.u j) y
    rw [signs]
    split
    · exact neg_pair _ _
    next hn => rw [hy,ite_eq_right (by rintro rfl; contradiction),neg_zero]
  have hc : g c.character = (-f) c.character := by
    have e : g (c.character + c.character) = (-f) (c.character + c.character) := by
      rw [c.twice_character,map_sum,map_sum]
      exact Finset.sum_congr rfl (fun j _ => hu j)
    rw [map_add,map_add] at e
    omega
  exact fun b => LinearMap.congr_fun (c.generate g (-f) hu hc) b

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Apply the actual vector kernel comparison on its original flag. -/
theorem vector_ideal (M : Orthogonal.Vector d n alt) (w : F.P ≃ₗ[ℤ] F.P) (hr : 1 ≤ r)
    (signs : ∀ j, w (M.c.u j) = if j.val < r then -M.c.u j else M.c.u j) :
    RingHom.ker (SpringerDifferenceTorus.difference w).pull.toRingHom ≤
      (SchemeKernel.equations (projection M.red M.family)).ideal := by
  obtain ⟨y,hy,hc⟩ := twice_coordinate M.c (first M.c.size)
  refine of_cocharacter (vectorAxis M) w y
    (negative_coordinate M.c hy w signs (show 0 < r from hr)) ?_
  intro S _ _ u hu
  have hu' : u^2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hu)
  rw [same_mark M.c hy hc u hu']
  exact congrArg M.spinAxis (Units.ext rfl : u = asUnit u.val hu)

theorem vector_minus (M : Orthogonal.Vector d n alt) (w : F.P ≃ₗ[ℤ] F.P) (hr : 1 ≤ r)
    (signs : ∀ j, w (M.c.u j) = if j.val < r then -M.c.u j else M.c.u j)
    (S : Type) [CommRing S] [Algebra K S] (x : G.Point S) :
    x ∈ minus (projection M.red M.family) F w S ↔ ∃! u : Sˣ, u^2 = 1 ∧ M.spinAxis u = x := by
  rw [(minus_eq_iff _ w).mpr (vector_ideal M w hr signs) S,MonoidHom.mem_ker,vector_kernel]

#print axioms twice_coordinate
#print axioms same_mark
#print axioms negative_coordinate
#print axioms vector_ideal
#print axioms vector_minus
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
