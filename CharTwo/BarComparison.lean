import CharTwo.BarAcyclic
import CharTwo.BarChain

/-!
# The multiplicative bar comparison in characteristic two

Given an ordered restricted PBW basis and the generator-level identity
for the square, the diagonal is an isomorphism on cohomology. This
proof constructs primitives in the diagonal kernel by finite elimination.
It does not assume Künneth, a spectral sequence, or any comparison of
cohomology groups.
-/
namespace CharTwo.Bar
noncomputable section
open MvPolynomial

variable {K V ι : Type} [Field K] [CharP K 2] [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V]
    [LinearOrder ι] [Fintype ι] (v : ι → V)
    (D : Differential K (MvPolynomial ι K)) (P : PBW.Presentation K v)
    (h : SquareCompatible v D)

include P h

theorem diagonal_kernel_exact (f : Cochain K V) (hc : d K V f = 0)
    (hz : diagonal v f = 0) : ∃ g : Cochain K V, diagonal v g = 0 ∧ d K V g = f :=
  PBW.kernel_exact v P (fun g hg => by rw [← diagonal_chain v D h, hg, map_zero]) f hc hz

/-- Every polynomial cycle lifts literally to a bar cycle. -/
theorem cycle_lift (z : D.cycles) :
    ∃ f : cycles K V, diagonal v f.val = z.val := by
  obtain ⟨f, hf⟩ := PBW.diagonal_surjective v P z.val
  have hz : diagonal v (d K V f) = 0 := by rw [← diagonal_chain v D h, hf, D.d_cycle]
  obtain ⟨g, hg, hd⟩ := diagonal_kernel_exact v D P h _ (d_sq f) hz
  exact ⟨⟨f - g, by rw [mem_cycles, map_sub, hd, sub_self]⟩, by
    change diagonal v (f - g) = _
    rw [map_sub, hf, hg, sub_zero]⟩

theorem cycle_lift_homogeneous (z : D.cycles) {n : ℕ} (hz : z.val.IsHomogeneous n) :
    ∃ f : cycles K V, f.val ∈ piece K V n ∧ diagonal v f.val = z.val := by
  obtain ⟨f, hf⟩ := cycle_lift v D P h z
  refine ⟨cyclePart K V n f, part_mem n f.val, ?_⟩
  change diagonal v (part K V n f.val) = _
  rw [diagonal_part, hf, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hz),
    ite_eq_left rfl]

/-- The polynomial boundary test also detects bar boundaries. -/
theorem diagonal_boundary_iff (f : cycles K V) :
    (∃ q, D.d q = diagonal v f.val) ↔ ∃ g, d K V g = f.val := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨g, hg⟩ := PBW.diagonal_surjective v P q
    have hc : d K V (f.val - d K V g) = 0 := by rw [map_sub, d_cycle, d_sq, sub_zero]
    have hz : diagonal v (f.val - d K V g) = 0 := by
      rw [map_sub, ← diagonal_chain v D h, hg, hq, sub_self]
    obtain ⟨b, _, hb⟩ := diagonal_kernel_exact v D P h _ hc hz
    exact ⟨b + g, by rw [map_add, hb, sub_add_cancel]⟩
  · rintro ⟨g, hg⟩
    exact ⟨diagonal v g, by rw [diagonal_chain v D h, hg]⟩

theorem compare_injective : Function.Injective (compare v D h) := by
  intro x y he
  obtain ⟨f, hf⟩ := cls_surjective K V (x - y)
  apply sub_eq_zero.mp
  rw [← hf]
  apply cls_eq_zero_iff.mpr
  apply (diagonal_boundary_iff v D P h f).mp
  apply (D.cls_eq_zero_iff (z := diagonalCycles v D h f)).mp
  rw [← compare_cls, hf, map_sub, he, sub_self]

theorem compare_surjective : Function.Surjective (compare v D h) := by
  intro x
  obtain ⟨z, rfl⟩ := D.cls_surjective x
  obtain ⟨f, hf⟩ := cycle_lift v D P h z
  exact ⟨cls K V f, congrArg D.cls
    (show diagonalCycles v D h f = z from Subtype.ext hf)⟩

/-- The diagonal identifies precisely the graded summands, with no
doubling of cohomological degrees. -/
theorem compare_degree (n : ℕ) :
    (degree K V n).map (compare v D h).toLinearMap =
      D.piece (homogeneousSubmodule ι K n) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact compare_mem v D h hx
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := D.mem_piece.mp hx
    obtain ⟨f, hf, he⟩ := cycle_lift_homogeneous v D P h z ((mem_homogeneousSubmodule _ _).mp hz)
    exact ⟨cls K V f, mem_degree.mpr ⟨f, hf, rfl⟩, congrArg D.cls
      (show diagonalCycles v D h f = z from Subtype.ext he)⟩

/-- Multiplicative comparison of the two actual cohomology quotients. -/
def comparison : H K V ≃ₐ[K] D.H :=
  AlgEquiv.ofBijective (compare v D h)
    ⟨compare_injective v D P h, compare_surjective v D P h⟩

@[simp] theorem comparison_cls (f : cycles K V) :
    comparison v D P h (cls K V f) = D.cls (diagonalCycles v D h f) := rfl

theorem comparison_degree (n : ℕ) :
    (degree K V n).map (comparison v D P h).toLinearMap =
      D.piece (homogeneousSubmodule ι K n) := compare_degree v D P h n

end
end CharTwo.Bar
