import PhaseTwo.ManuscriptSteinbergExtremal

/-! # Actual finite-dimensional fundamental modules from the group and the simple coroot coordinates -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

variable [Infinite K] [Algebra.FiniteType K A] [IsDomain A]

theorem BigCell.module_exists (g : Geometry d) {a : F.P} (h : BigCell.Realizes d a) :
    ∃ V : Highest F, V.wt V.top = a ∧
      ∀ j, j ≠ V.top → d.height (V.wt j) < d.height a := by
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := fun h0 => one_ne_zero (hx.one.symm.trans (by rw [h0,map_zero]))
  obtain ⟨V,e,hi,hc,_,he,hm⟩ := BigCell.translated g.separating d hn
  obtain ⟨ht,c,hc',ht'⟩ := hx.extremal g e hi hc he V.top hm
  refine ⟨V,ht,fun j hj => ?_⟩
  by_contra! hle
  obtain ⟨_,u,_,hu⟩ := hx.extremal g e hi hc he j (fun i =>
    (hm i).trans (ht ▸ hle))
  have h : c • V.b j = u • V.b V.top := by
    apply hi
    rw [map_smul,map_smul,hu,ht',smul_comm]
  have hv := congrArg (V.b.coord j) h
  rw [map_smul,map_smul,Module.Basis.coord_apply,Module.Basis.coord_apply,
    Module.Basis.repr_self,Module.Basis.repr_self,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hj,smul_zero,smul_eq_mul,mul_one] at hv
  exact hc' hv

theorem family [IsIntegrallyClosed A] (g : Geometry d) (D : System d)
    (h : ∀ i, d.Dominant (D.ω i)) : Nonempty (Family D) := by
  choose V wt lt using fun i => BigCell.module_exists g (BigCell.fundamental g D i (h i))
  exact ⟨⟨V,wt,lt⟩⟩

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
