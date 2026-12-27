import PhaseTwo.ManuscriptSpringerDegrees

/-!
# Extracting coordinate polynomials for the positive signed-root spaces
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

/-- Index the signed roots strictly positive on a chosen cocharacter. -/
structure Slice (d : F.Data) (η : F.Y) (ι : Type) where
  j : ι → d.signedRoots
  inj : Function.Injective j
  pos : ∀ i, 0 < Lattice.pair (j i).val η
  surj : ∀ a : d.signedRoots, 0 < Lattice.pair a.val η → ∃ i, j i = a

variable [IsAlgClosed K] [Algebra.FiniteType K A]

def readRoot (hr : d.RootRank) (j : d.signedRoots) : Module.Dual K G.lie where
  toFun v := ((columnBasis hr).symm v).2 j
  map_add' v w := by rw [map_add]; rfl
  map_smul' t v := by rw [map_smul]; rfl

theorem root_dual (hr : d.RootRank) (i j : d.signedRoots) :
    readRoot hr j (d.signedVector i) = if i = j then 1 else 0 := by
  have he : (columnBasis hr) (0,Pi.single i 1) = d.signedVector i := by
    change d.rootEmbedding _ = _
    rw [rootEmbedding_apply,Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp only [Pi.single_eq_of_ne hk,zero_smul]
    exact fun hn => (hn (Finset.mem_univ _)).elim
  rw [←he]
  change ((columnBasis hr).symm ((columnBasis hr) _)).2 j = _
  simp only [LinearEquiv.symm_apply_apply,Pi.single_apply]
  by_cases h : i = j <;> simp [h,eq_comm]

theorem dual_element (hr : d.RootRank) (i : d.signedRoots) :
    ∃ b : A, ∀ v : G.lie, v.val.lin b = readRoot hr i v := by
  let := finiteLie G
  obtain ⟨b,hb⟩ := jetSurjective G (readRoot hr i)
  exact ⟨b,LinearMap.congr_fun hb⟩

namespace Slice
variable [Fintype ι] (s : Slice d η ι)

def order (s : Slice d η ι) (i : ι) : ℕ := (Lattice.pair (s.j i).val η).toNat

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Fintype ι] in
theorem order_eq (i : ι) : Lattice.pair (s.j i).val η = s.order i :=
  (Int.toNat_of_nonneg (s.pos i).le).symm

theorem leading (hr : d.RootRank) {n : ℕ} (hn : 0 < n) {v : G.lie} (hv : Eigen η n v) :
    (∑ i ∈ Finset.univ.filter (fun i => s.order i = n),
      readRoot hr (s.j i) v • d.signedVector (s.j i)) = v := by
  let f (j : d.signedRoots) := readRoot hr j v • d.signedVector j
  have he : ∑ j, f j = v := by
    have h : d.rootEmbedding ((columnBasis hr).symm v) = v :=
      (columnBasis hr).apply_symm_apply _
    rw [rootEmbedding_apply,toral_zero hr hv hn,Submodule.coe_zero,zero_add] at h
    exact h
  let u := Finset.univ.filter (fun i => s.order i = n)
  have hz : ∑ j ∈ u.image s.j, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    by_cases h : readRoot hr j v = 0
    · simp only [f,h,zero_smul]
    have hm := degree_at hr hv j h
    obtain ⟨i,rfl⟩ := s.surj j (by omega)
    have hi := s.order_eq i
    exact (hj (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩)).elim
  rw [Finset.sum_image s.inj.injOn] at hz
  exact hz.trans he

theorem frame (g : Geometry d) (hr : d.RootRank) :
    ∃ e : Frame F η ι, (∀ i, e.weight i = (s.j i).val) ∧ (∀ i, e.degree i = s.order i) := by
  choose q hq using fun i => g.lift (s.j i).property (d.signedVector_weight (s.j i))
  choose b hb using fun i => dual_element hr (s.j i)
  refine ⟨⟨fun i => (s.j i).val,q,s.order,s.order_eq,
    fun i => by have := s.pos i; have := s.order_eq i; omega,b,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · intro i j
    rw [hq,hb,root_dual]
    simp only [s.inj.eq_iff]
  intro n hn v hv
  simpa only [hq, hb] using s.leading hr hn hv

end Slice

end
end PhaseTwo.ManuscriptSpringer
