import PhaseTwo.NormalSplitSelect
import PhaseTwo.HeightUniversal

/-! # Descent of all partial sums in a geometric height layer -/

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

structure Level {G : AffineGroup K A} (red : G.Reductive)
    (X : G.AlgebraAction B) (Y : (G.extendField L).AlgebraAction U)
    {F : (G.extendField L).Flag} (d : F.Data) (m : ℤ)
    {f : B →+* U} (hb : Scalar.Extends K L f) where
  coaction : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b)
  labels : Finset d.Λ
  ht : ∀ i ∈ labels, d.height i.val = m
  block : d.SectionBlock Y.rep (d.W Y.rep (m-1)) (d.W Y.rep m) labels
  map : labels → B →ₗ[K] A
  act : ∀ i, X.rep.Intertwines G.leftRegular.rep (map i)
  scale : labels → L
  ne : ∀ i, scale i ≠ 0
  row : ∀ i (x : d.W Y.rep m),
    (G.extendField L).regular (NormalField.change hb (Scalar.Extends.original K L A) (map i) x.val) =
      scale i • (block.row x i.val).val

open DefectGood in
omit [CharP K 2] [Algebra.FiniteType K A] in
include hx hs in
theorem level_exists (red : G.Reductive) {D : Type} [CommRing D] [Algebra L D]
    {Z : (G.extendField L).AlgebraAction D} (r : Retract Z Y) (p : d.SectionData)
    (e : d.HeightIso Z) (u : d.UpperIso Z) (m : ℤ) :
    Nonempty (Level red X Y d m hb) := by
  let S := r.labels p.expansion u m
  choose w c hn he using fun i : S => select hb hx hs r p e u p.expansion i.property
  exact ⟨⟨hx,S,fun i hi => ((r.mem_labels p.expansion u m i).mp hi).1,
    r.block p e u p.expansion m,fun i => entry σ X i.val.val (w i),
    fun i => entry_intertwines _ _ _ _,c,hn,he⟩⟩

namespace Level
variable {hb} (q : Level red X Y d m hb)

def cut (s : Finset d.Λ) : Submodule K B := ground hb (q.block.part s)

theorem cut_empty : q.cut ∅ = (height red X).space (m-1) := by
  rw [cut,q.block.part_empty]
  exact Submodule.ext fun x => (mem_height hb q.coaction d red (m-1) x).symm

theorem cut_full : q.cut q.labels = (height red X).space m := by
  rw [cut,q.block.part_full]
  exact Submodule.ext fun x => (mem_height hb q.coaction d red m x).symm

omit [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] in
theorem cut_mono {s t : Finset d.Λ} (h : s ⊆ t) : q.cut s ≤ q.cut t :=
  fun _ hx => q.block.part_mono h hx

omit [CharP K 2] in
theorem row_iff (i : q.labels) (x : d.W Y.rep m) :
    NormalField.change hb (Scalar.Extends.original K L A) (q.map i) x.val = 0 ↔
      q.block.row x i.val = 0 := by
  have sep := (G.extendField L).separating_of_smooth (red.extendField L).smooth
  constructor
  · intro he
    apply Subtype.ext
    apply (smul_eq_zero.mp (show q.scale i • (q.block.row x i.val).val = 0 by
      rw [← q.row,he,map_zero])).resolve_left (q.ne i)
  intro he
  apply sep
  intro g
  rw [map_zero]
  exact congrFun ((q.row i x).trans (by rw [he,Submodule.coe_zero,smul_zero])) g

end Level
end PhaseTwo.NormalSplit
