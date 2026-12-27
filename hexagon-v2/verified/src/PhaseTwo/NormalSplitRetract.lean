import PhaseTwo.NormalSplitExtend
import PhaseTwo.NormalFieldIntrinsic

/-! # Split good filtrations of all ground forms of geometric Tate summands -/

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

variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open HeightField

open DefectGood NormalField CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.TheoremD

include hs in
theorem strong_of_retract (red : G.Reductive) (d : F.Data)
    (r : Retract ((G.extendField L).tateUntwist (red.extendField L).smooth) (action L X)) :
    Strong red d X := by
  let s := red.extendField L
  obtain ⟨e,_⟩ := (d.weights_and_degrees s).tate.height
  obtain ⟨u⟩ := (d.weights_and_degrees s).tate.upper
  let h := Scalar.Extends.original K L B
  refine of_levels hs red ?_ (fun n => level_exists h (action_scalar L X) hs red r
    (d.orderSectionData s) e (u.upper s) n)
  apply le_bot_iff.mp
  intro x hx
  have hy := (mem_height h (action_scalar L X) d red _ x).mp hx
  have hz := r.incl_level hy
  rw [e.W_negative (by omega),Submodule.mem_bot] at hz
  apply (Submodule.mem_bot K).mpr
  apply h.injective
  apply r.left_inv.injective
  rw [map_zero,map_zero,hz]

section
variable {C : Type} [CommRing C] [Algebra K C] {V : G.AlgebraAction C} {i : B →ₐ[K] C}
    [IsDomain B] [IsAlgClosed K]

theorem normalized_split (red : G.Reductive)
    {Z : G.AlgebraAction (Norm B)} (hz : X.Equivariant Z (toNorm K B))
    (h : Normalizes X V i) (hg : GoodModel red V) :
    Nonempty (SplitAlgebra (G.tateUntwist red.smooth) Z) := by
  obtain ⟨e,he⟩ := Rep.normalization_equiv h
  let := h.target
  let : CharP C 2 := charP_of_injective_ringHom (algebraMap K C).injective _
  have hi : RationalIso Z V e := by
    apply rationalIso_of_points (G.separating_of_smooth red.smooth)
    intro g z
    obtain ⟨b,hb⟩ := Rep.normalization_squares h z
    apply frobenius_inj C 2
    change (V.act g (e z)) ^ 2 = (e (Z.act g z)) ^ 2
    rw [← map_pow,← map_pow,← map_pow,← map_pow,← hb,he,Equivariant.on_act h.equivariant]
    have h' : Z.act g (algebraMap B _ b) = algebraMap B _ (X.act g b) := Equivariant.on_act hz g b
    rw [h',he]
  obtain ⟨r⟩ := hg.split
  exact ⟨r.transport hi.symm⟩

end

end PhaseTwo.NormalSplit
