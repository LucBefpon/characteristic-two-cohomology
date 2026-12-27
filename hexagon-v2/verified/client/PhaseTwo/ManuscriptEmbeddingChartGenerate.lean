import PhaseTwo.ManuscriptEmbeddingChartPower

/-!
# The linear system in degree d still contains every original generator
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

theorem part_le (h : Pair T L M N b) (n : ℕ) : M^n ≤ T.toSubmodule := by
  intro x hx
  exact M.pow_induction_on_left (C := fun x => x ∈ T)
    T.algebraMap_mem (fun _ _ => T.add_mem) (fun _ hm _ => T.mul_mem (h.regular hm)) hx

theorem pair_le_pow (h : Pair T L M N b) (n : ℕ) (hn : 0 < n) : M ≤ M^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  have he : 1 ≤ M^m := by
    simpa only [one_pow] using pow_mono (Submodule.one_le.mpr h.one) m
  exact (one_mul M).ge.trans (mul_le_mul' he le_rfl)

def coordinates (h : Pair T L M N b) (n : ℕ) : (↥(M^n)) →ₗ[K] T :=
  (M^n).subtype.codRestrict T.toSubmodule (fun x => part_le h n x.property)

theorem coordinates_generate (h : Pair T L M N b) (n : ℕ) (hn : 0 < n) :
    Algebra.adjoin K (Set.range (coordinates h n)) = ⊤ := by
  let U := Algebra.adjoin K (Set.range (coordinates h n))
  have he : T ≤ U.map T.val := by
    apply h.generates.trans
    refine Algebra.adjoin_le ?_
    intro x hx
    exact ⟨_,(show coordinates h n ⟨x,pair_le_pow h n hn hx⟩ ∈ U from
      Algebra.subset_adjoin ⟨_,rfl⟩),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z,hz,he'⟩ := he x.property
  exact (Subtype.ext (show (z : E) = (x : E) from he') : z = x) ▸ hz

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
