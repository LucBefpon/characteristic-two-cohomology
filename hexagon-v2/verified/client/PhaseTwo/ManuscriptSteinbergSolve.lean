import PhaseTwo.ManuscriptSteinbergTriangular

/-! # Successive substitutions give a polynomial inverse to the triangular trace equations -/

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

def solve (x : Fin F.rank → R) : ℕ → Fin F.rank → R
  | 0 => 0
  | n+1 => fun i => x i - V.rest i (solve x n)

theorem stationary (x : Fin F.rank → R) (n : ℕ) (i : Fin F.rank)
    (hi : d.height (D.ω i) ≤ n) : V.solve x (n+1) i = V.solve x n i := by
  induction n generalizing i with
  | zero => have := D.regular i; omega
  | succ n ih =>
    rw [solve]
    have he : V.rest i (V.solve x (n+1)) = V.rest i (V.solve x n) :=
      V.triangular _ _ _ (fun j hj => ih j (by omega))
    change x i - V.rest i (V.solve x (n+1)) = _
    rw [he,solve]

theorem solvable (x : Fin F.rank → R) :
    ∃ y : Fin F.rank → R, ∀ i, y i + V.rest i y = x i := by
  let n := Finset.univ.sup (fun i => (d.height (D.ω i)).toNat)
  refine ⟨V.solve x n,fun i => ?_⟩
  have hn : (d.height (D.ω i)).toNat ≤ n :=
    Finset.le_sup (f := fun j => (d.height (D.ω j)).toNat) (Finset.mem_univ i)
  have hs := V.stationary x n i (by omega)
  rw [solve] at hs
  exact (eq_sub_iff_add_eq.mp hs.symm)


end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
