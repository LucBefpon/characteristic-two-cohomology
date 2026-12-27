import Extension.WeylInvolutions

/-! # §9, the mod-two rank for the two rank-two tables -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

open CharTwo.OrbitLattice Module

theorem zero_of_double (hw : ∀ x, ∃ t : F.P, x - w x = t+t) : a_w w = 0 := by
  have hz : diffMod2 w = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := reduce_surjective x
    rw [diffMod2_reduce]
    exact (reduce_zero _).mpr (hw u)
  rw [a_w,hz,LinearMap.range_zero,finrank_bot]

theorem rank_neg (hw : ∀ i, w i = -i) : a_w w = 0 :=
  zero_of_double fun x => ⟨x,by rw [hw,sub_neg_eq_add]⟩

theorem rank_zero (hw : ∀ i, w i = -d.rootReflection a i)
    (he : ∃ x : F.P, a = x+x) : a_w w = 0 := by
  obtain ⟨t,rfl⟩ := he
  refine zero_of_double fun x => ⟨x - Lattice.pair x (d.coroot (t+t)) • t,?_⟩
  rw [hw,reflection_apply,sub_neg_eq_add,smul_add]
  abel

/-- For a simple root with fundamental weight, the image modulo two
is exactly the span of the reduced root. -/
theorem mod_two_range (hw : ∀ i, w i = -d.rootReflection a i)
    (hp : ∃ x : F.P, Lattice.pair x (d.coroot a) = 1) :
    LinearMap.range (diffMod2 w) = ZMod 2 ∙ reduce a := by
  have he (x : F.P) : diffMod2 w (reduce x) =
      -(Lattice.pair x (d.coroot a)) • reduce a := by
    rw [diffMod2_reduce,hw,reflection_apply,sub_neg_eq_add,← add_sub_assoc]
    change reduceLinear _ (x+x - Lattice.pair x (d.coroot a) • a) = _
    rw [map_sub,reduceLinear_apply (x+x),(reduce_zero _).mpr ⟨x,rfl⟩,
      zero_sub,map_smul,reduceLinear_apply,neg_smul]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := reduce_surjective x
    rw [he]
    exact Submodule.mem_span_singleton.mpr
      ⟨↑(-Lattice.pair u (d.coroot a)),by rw [Int.cast_smul_eq_zsmul]⟩
  obtain ⟨u,hu⟩ := hp
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact ⟨-reduce u,by rw [map_neg,he,hu,neg_smul,one_smul,neg_neg]⟩

theorem rank_one (hw : ∀ i, w i = -d.rootReflection a i)
    (hp : ∃ x : F.P, Lattice.pair x (d.coroot a) = 1)
    (hn : ¬ ∃ x : F.P, a = x+x) : a_w w = 1 := by
  rw [a_w,mod_two_range hw hp]
  exact finrank_span_singleton ((reduce_zero a).not.mpr hn)

end
end PhaseTwo.ManuscriptTable
