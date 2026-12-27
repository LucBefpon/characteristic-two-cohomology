import PhaseTwo.GroundSectionEntries
import PhaseTwo.GroundDiagonal

/-! # Multiplication of the descended sections is the usual section multiplication -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
namespace Normalization
variable {p : Model d X Y e} (N : Normalization p)
open AddMonoidAlgebra

def atPoint (g : (G.extendField L).Point L) : Cartan d →+* AddMonoidAlgebra L d.Λ :=
  (diagonal N.t).toRingHom.comp ((mapRingHom d.Λ
    ((Pi.evalRingHom (fun _ => L) g).comp (evaluate G L).toRingHom)).comp
      (family d).sums.val.toRingHom)

theorem atPoint_coeff (g : (G.extendField L).Point L) (z : Cartan d) (i : d.Λ) :
    (N.atPoint g z).coeff i = evaluate G L (z.val.coeff i) g * N.scale i := by
  rw [atPoint,RingHom.comp_apply]
  change (diagonal N.t (mapRingHom _ _ _)).coeff i = _
  rw [diagonal_coeff,coeff_mapRingHom]
  rfl

def modelAt (p : Model d X Y e) (g : (G.extendField L).Point L) : R →+* AddMonoidAlgebra L d.Λ :=
  (mapRingHom d.Λ ((frobenius L 2).comp (Pi.evalRingHom (fun _ => L) g))).comp
    (d.cartanFamily.sums.val.toRingHom.comp (p.E.toRingHom.comp e))

theorem modelAt_coeff (p : Model d X Y e) (g : (G.extendField L).Point L) (x : R) (i : d.Λ) :
    (modelAt p g x).coeff i = value p i g (e x) := by
  rw [modelAt,RingHom.comp_apply,coeff_mapRingHom]
  rfl

variable [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem separate {z w : Cartan d} (he : ∀ g, N.atPoint g z = N.atPoint g w) : z = w := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply evaluate_injective (L := L) s
  funext g
  apply mul_right_cancel₀ (N.nonzero i)
  rw [← N.atPoint_coeff,← N.atPoint_coeff,he]

def rows (x : R) : Cartan d :=
  ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (p.E (e x)).val.coeff.support
    (fun i => N.entry i x)
    (fun i hi => Finsupp.mem_support_iff.mpr (fun h => hi ((N.entry_zero_iff s i x).mpr h)))),
    fun i => N.entry_mem i x⟩

theorem rows_coeff (x : R) (i : d.Λ) : (N.rows s x).val.coeff i = N.entry i x := rfl

theorem atPoint_rows (x : R) (g : (G.extendField L).Point L) :
    N.atPoint g (N.rows s x) = modelAt p g x := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [N.atPoint_coeff,N.rows_coeff,N.entry_value,modelAt_coeff]

theorem rows_add (x y : R) : N.rows s (x+y) = N.rows s x + N.rows s y := by
  apply N.separate s
  intro g
  rw [map_add,N.atPoint_rows,N.atPoint_rows,N.atPoint_rows,map_add]

theorem rows_mul (x y : R) : N.rows s (x*y) = N.rows s x * N.rows s y := by
  apply N.separate s
  intro g
  rw [map_mul,N.atPoint_rows,N.atPoint_rows,N.atPoint_rows,map_mul]

theorem rows_one : N.rows s 1 = 1 := by
  apply N.separate s
  intro g
  rw [N.atPoint_rows,map_one,map_one]

theorem rows_smul (c : K) (x : R) : N.rows s (c • x) = c • N.rows s x := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [rows_coeff,map_smul,Subalgebra.coe_smul,coeff_smul,Finsupp.smul_apply,rows_coeff]

def hom : R →ₐ[K] Cartan d where
  toFun := N.rows s
  map_add' := N.rows_add s
  map_mul' := N.rows_mul s
  map_one' := N.rows_one s
  map_zero' := by
    have h := N.rows_smul s 0 1
    rwa [zero_smul,zero_smul] at h
  commutes' c := by
    have h := N.rows_smul s c 1
    rwa [N.rows_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h

end Normalization
end
end PhaseTwo.GroundSection
