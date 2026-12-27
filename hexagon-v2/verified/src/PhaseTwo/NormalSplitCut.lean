import PhaseTwo.NormalSplitLevel
import PhaseTwo.GaloisFiltrationFactor

/-! # Scalar extension and rationality of partial sums of one layer -/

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

namespace Level
variable {hb} (q : Level red X Y d m hb)

omit [CharP K 2] in
theorem part_iff (s : Finset d.Λ) (x : U) :
    x ∈ q.block.part s ↔ x ∈ d.W Y.rep m ∧ ∀ i : q.labels, i.val ∉ s →
      NormalField.change hb (Scalar.Extends.original K L A) (q.map i) x = 0 := by
  rw [q.block.mem_part s x]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun i hi => (q.row_iff i ⟨x,hx⟩).mpr (h i hi)⟩
  rintro ⟨hx,h⟩
  refine ⟨hx,fun i hi => ?_⟩
  by_cases hl : i ∈ q.labels
  · exact (q.row_iff ⟨i,hl⟩ ⟨x,hx⟩).mp (h ⟨i,hl⟩ hi)
  have h₀ : q.block.row ⟨x,hx⟩ ∈ d.sectionSupport q.labels := by
    rw [← q.block.range]
    exact LinearMap.mem_range_self _ _
  exact (d.mem_sectionSupport _ _).mp h₀ i hl

theorem cut_iff (s : Finset d.Λ) (x : B) :
    x ∈ q.cut s ↔ x ∈ (height red X).space m ∧ ∀ i : q.labels, i.val ∉ s → q.map i x = 0 := by
  rw [cut,mem_ground,q.part_iff,mem_height hb q.coaction d red]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => by
    rw [NormalField.change_apply,map_eq_zero_iff _ (Scalar.Extends.original K L A).injective]

theorem cut_scalar (s : Finset d.Λ) :
    extendSpace hb (q.cut s) = q.block.part s := by
  ext x
  rw [mem_extendSpace]
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := hb.expand x
    rw [← ht]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_ground hb _ _).mp (hx _))
  intro hx u
  obtain ⟨hx',h⟩ := (q.part_iff s x).mp hx
  rw [← height_space hb q.coaction d red,mem_extendSpace] at hx'
  refine (q.cut_iff s _).mpr ⟨hx' u,fun i hi => ?_⟩
  rw [← NormalField.change_part hb (Scalar.Extends.original K L A),h i hi,map_zero]

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem map_act (i : q.labels) (v : G.Dual) (x : B) :
    q.map i (X.rep.action v x) = G.leftRegular.rep.action v (q.map i x) :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp (q.act i) v x).symm

theorem cut_stable (s : Finset d.Λ) : X.rep.CoeffStable (q.cut s) := by
  intro v x hx
  obtain ⟨hm,h⟩ := (q.cut_iff s x).mp hx
  refine (q.cut_iff s _).mpr ⟨height_stable red X m v x hm,fun i hi => ?_⟩
  rw [q.map_act,h i hi,map_zero]

theorem map_mem (i : q.labels) {x : B} (hx : x ∈ (height red X).space m) :
    q.map i x ∈ induced d i.val.val := by
  have h := q.row i ⟨f x,(mem_height hb q.coaction d red _ _).mp hx⟩
  change (G.extendField L).regular
    (NormalField.change hb (Scalar.Extends.original K L A) (q.map i) (f x)) = _ at h
  rw [NormalField.change_apply] at h
  rw [induced_iff]
  exact h.symm ▸ (d.nabla i.val.val).smul_mem (q.scale i) (q.block.row
    ⟨f x,(mem_height hb q.coaction d red _ _).mp hx⟩ i.val).property

end Level
end PhaseTwo.NormalSplit
