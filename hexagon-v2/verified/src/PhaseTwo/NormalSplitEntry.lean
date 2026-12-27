import PhaseTwo.NormalSplitProjection
import PhaseTwo.NormalFieldProjection

/-! # Matrix coefficients on the ordinary group and ground induced sections -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open Representation GroundFiltration

def entry {r : ℕ} (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction B)
    (μ : Lattice r) (u : B →ₗ[K] K) : B →ₗ[K] A :=
  X.rep.inverseCoeff (u.comp (project σ X μ))

theorem entry_intertwines {r : ℕ} (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction B)
    (μ : Lattice r) (u : B →ₗ[K] K) :
    X.rep.Intertwines G.leftRegular.rep (entry σ X μ u) := X.rep.inverseCoeff_left _

def evaluate (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    A →ₗ[K] ((G.extendField L).Point L → L) where
  toFun x g := (G.restrictPoint L L g).eval x
  map_add' x y := funext fun g => map_add (G.restrictPoint L L g).eval x y
  map_smul' c x := funext fun g => map_smul (G.restrictPoint L L g).eval c x

def induced [Infinite L] (d : F.Data) (a : F.P) : Submodule K A :=
  ((d.nabla a).restrictScalars K).comap (evaluate G L)

theorem induced_iff [Infinite L] (d : F.Data) (a : F.P) (x : A) :
    x ∈ induced d a ↔ evaluate G L x ∈ d.nabla a := Iff.rfl

variable [CharP L 2] [IsAlgClosed L]
include hx hs

theorem entry_ground (d : F.Data) (μ : F.P) (u : B →ₗ[K] K) (x : B)
    (g : (G.extendField L).Point L) :
    evaluate G L (entry σ X μ u x) g =
      scalar L u (hb.equiv.symm ((d.split Y.rep).proj μ (Y.rep.onPoints g⁻¹ (f x)))) := by
  rw [entry,Representation.inverseCoeff]
  change (G.restrictPoint L L g).eval (G.σ _) = _
  rw [← Point.inv_eval,X.rep.coeff_test,scalar_comp,← project_eq hb hx hs,← onTest hb hx,
    ← hb.equiv_one,hb.equiv.symm_apply_apply,← map_inv]

theorem entry_value (d : F.Data) (μ : F.P) (u : B →ₗ[K] K) (x : U)
    (g : (G.extendField L).Point L) :
    g.eval (NormalField.change hb (Scalar.Extends.original K L A) (entry σ X μ u) x) =
      scalar L u (hb.equiv.symm ((d.split Y.rep).proj μ (Y.rep.onPoints g⁻¹ x))) := by
  obtain ⟨s,he⟩ := hb.expand x
  rw [← he,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul,map_smul,map_smul,map_smul,NormalField.change_apply]
  exact congrArg (_ • ·) (entry_ground hb hx hs d μ u _ g)

end PhaseTwo.NormalSplit
