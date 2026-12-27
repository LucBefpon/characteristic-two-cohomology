import PhaseTwo.GaloisBlockProductSum
import PhaseTwo.GaloisProjectionSubmodule

/-! # Ground-field reconstruction of every homogeneous space and its intersections -/

noncomputable section
namespace PhaseTwo.GaloisBlock.System
open CharTwo CharTwo.AffineGroup PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 460000

variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable {s} {δ ε : Type} {D : δ → Submodule K R} {F : ε → Submodule K R}
    {deg : I → δ} {f : I → ε} (h : s.Grade D deg)
include h

theorem Grade.pair (h' : s.Grade F f) :
    s.Grade (fun k : δ × ε => D k.1 ⊓ F k.2) (fun i => (deg i, f i)) where
  layer i x := by
    apply (GaloisProjection.submodule_iff _ _).mpr
    exact fun u => ⟨(GaloisProjection.submodule_iff _ _).mp (h.layer i x) u,
      (GaloisProjection.submodule_iff _ _).mp (h'.layer i x) u⟩
  away i k x hx hn := by
    have e := (GaloisProjection.submodule_iff _ _).mp hx
    by_cases he : deg i = k.1
    · exact h'.away i k.2 x ((GaloisProjection.submodule_iff _ _).mpr fun u => (e u).2)
        (fun h₂ => hn (Prod.ext he h₂))
    exact h.away i k.1 x ((GaloisProjection.submodule_iff _ _).mpr fun u => (e u).1) he

variable [FiniteDimensional K E]

theorem Grade.choose_index (i : I) : deg (s.choose (s.index i)) = deg i :=
  h.on_orbit (s.index_iff.mp (s.index_choose _))

theorem Grade.choose_mem {a : s.Index} {i : I} (hi : i ∈ a.val) :
    deg (s.choose a) = deg i := by
  obtain ⟨j,rfl⟩ := s.index_onto a
  exact (h.choose_index j).trans (h.on_orbit hi).symm

theorem Grade.block_layer (i : I) (x : E ⊗[K] R) :
    s.block i x ∈ (D (deg i)).baseChange E := by
  rw [block,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j hj => (h.on_orbit hj) ▸ h.layer j x

theorem Grade.block_away (i : I) (k : δ) (x : E ⊗[K] R)
    (hx : x ∈ (D k).baseChange E) (hi : deg i ≠ k) : s.block i x = 0 := by
  rw [block,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j hj => h.away j k x hx (fun e => hi ((h.on_orbit hj).symm.trans e))

variable [IsGalois K E]

theorem Grade.projection_layer (a : s.Index) (x : R) :
    s.projection a x ∈ D (deg (s.choose a)) := by
  rw [← GaloisProjection.one_mem E,projection,← s.ground_tmul]
  exact h.block_layer _ _

theorem Grade.projection_away (a : s.Index) (k : δ) (x : R)
    (hx : x ∈ D k) (ha : deg (s.choose a) ≠ k) : s.projection a x = 0 := by
  apply GaloisProjection.one_injective E (K := K)
  change (1:E) ⊗ₜ[K] s.ground (s.choose a) x = (1:E) ⊗ₜ[K] (0:R)
  rw [← s.ground_tmul,TensorProduct.tmul_zero]
  exact h.block_away _ k _ ((GaloisProjection.one_mem E _ x).mpr hx) ha

theorem Grade.piece_layer (a : s.Index) : s.piece a ≤ D (deg (s.choose a)) := by
  rintro _ ⟨x,rfl⟩
  exact h.projection_layer a x

theorem Grade.layer_eq (k : δ) :
    D k = ⨆ a : s.Index, ⨆ _ : deg (s.choose a) = k, s.piece a := by
  apply le_antisymm
  · intro x hx
    have ht := s.projection_total x (t := (s.projection_finite x).toFinset)
      (fun _ he => (Set.Finite.mem_toFinset _).mpr he)
    rw [← ht]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hz : s.projection a x ≠ 0 := (Set.Finite.mem_toFinset _).mp ha
    have he : deg (s.choose a) = k :=
      Classical.byContradiction fun hn => hz (h.projection_away a k x hx hn)
    exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem he ⟨x,rfl⟩)
  refine iSup_le fun a => iSup_le fun ha => ?_
  rw [← ha]
  exact h.piece_layer a

theorem Grade.mem_iff (k : δ) (x : R) :
    x ∈ D k ↔ ∀ a : s.Index, deg (s.choose a) ≠ k → s.projection a x = 0 := by
  refine ⟨fun hx a => h.projection_away a k x hx,fun hx => ?_⟩
  have ht := s.projection_total x (t := (s.projection_finite x).toFinset)
    (fun _ he => (Set.Finite.mem_toFinset _).mpr he)
  rw [← ht]
  refine Submodule.sum_mem _ fun a ha => ?_
  by_cases he : deg (s.choose a) = k
  · rw [← he]
    exact h.projection_layer _ _
  rw [hx a he]
  exact Submodule.zero_mem _

end PhaseTwo.GaloisBlock.System
