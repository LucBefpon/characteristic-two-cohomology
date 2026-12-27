import PhaseTwo.ManuscriptSteinbergBlocks

/-! # Fundamental traces along the Steinberg product -/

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

namespace Family
variable {D : System d} (V : Family D)

def rest (i : Fin F.rank) (z : Fin F.rank → R) : R :=
  (∑ j ∈ Finset.univ.erase (V.rep i).top,
    (∏ k, D.scale ((V.rep i).wt j) z k) *
      algebraMap K R ((V.rep i).mat (D.cells 1) j j)) - Fintype.card (V.rep i).I

theorem rest_map (i : Fin F.rank) (f : R →ₐ[K] K) (z : Fin F.rank → R) :
    f (V.rest i z) = V.rest i (f ∘ z) := by
  unfold rest
  simp only [map_sub,map_sum,map_mul,map_prod,AlgHom.commutes,map_natCast,
    System.scale,apply_ite f,map_pow,map_zero,Function.comp_apply]

theorem formula [Infinite K] (i : Fin F.rank) (z : Fin F.rank → K) :
    (D.cells z).eval (V.χ i) = z i + V.rest i z := by
  rw [χ,map_sub,map_natCast,(V.rep i).tr_eval,Matrix.trace]
  simp only [Matrix.diag_apply,D.weight_block (V.rep i) z]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (V.rep i).top),V.highest,
    D.scale_fundamental,D.cells_top _ (V.top i),mul_one,add_sub_assoc]
  rfl


end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
