import PhaseTwo.NormalSplitLine
import PhaseTwo.NormalSplitEntry

/-! # Recover each geometric costandard quotient by one ground matrix coefficient -/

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

open Representation GroundFiltration DefectGood CharTwo.Symbol

variable [CharP L 2] [IsAlgClosed L] {D : Type} [CommRing D] [Algebra L D]
    {Z : (G.extendField L).AlgebraAction D} (r : Retract Z Y) (p : d.SectionData)
    (e : d.HeightIso Z) (u : d.UpperIso Z) (h : d.Expansion)

include hx hs p in
theorem select {m : ℤ} {i : d.Λ} (hi : i ∈ r.labels h u m) :
    ∃ (w : B →ₗ[K] K) (c : L), c ≠ 0 ∧ ∀ (x : d.W Y.rep m),
      (G.extendField L).regular
        (NormalField.change hb (Scalar.Extends.original K L A) (entry σ X i.val w) x.val) =
        c • (r.row e m x i).val := by
  obtain ⟨y,hy⟩ := normalized_row r p e u h hi
  have hn := detects r e y (i := i) (by rw [hy]; exact one_ne_zero)
  let a := (d.split Y.rep).proj i.val y.val
  obtain ⟨w,hw⟩ : ∃ w : B →ₗ[K] K, scalar L w (hb.equiv.symm a) ≠ 0 := by
    by_contra! h₀
    apply hn
    apply hb.equiv.symm.injective
    rw [map_zero]
    exact scalar_ext fun v => (h₀ v).trans (map_zero _).symm
  refine ⟨w,_,hw,fun x => ?_⟩
  let q := r.block p e u h m
  funext g
  have h₀ := projected_scale r p e u ((r.mem_labels h u m i).mp hi).1 hy
    ⟨_,q.stable g⁻¹ _ x.property⟩
  have h₁ : r.row e m ⟨_,q.stable g⁻¹ _ x.property⟩ i =
      inducedAct d.weights i.val g⁻¹ (r.row e m x i) := q.action g⁻¹ x i
  change (d.split Y.rep).proj i.val (Y.rep.onPoints g⁻¹ x.val) = _ at h₀
  rw [h₁] at h₀
  change _ = (r.row e m x i).val ((g⁻¹)⁻¹ * 1) • (d.split Y.rep).proj i.val y.val at h₀
  rw [inv_inv,mul_one] at h₀
  rw [regular_apply,entry_value hb hx hs,h₀,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end PhaseTwo.NormalSplit
