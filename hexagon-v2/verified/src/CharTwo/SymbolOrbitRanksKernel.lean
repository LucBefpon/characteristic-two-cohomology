import CharTwo.SymbolOrbitRanksTranspose

/-! # Lifting cascade relations and the rank sum formula -/

noncomputable section
namespace CharTwo.OrbitLattice
open Matrix
set_option autoImplicit false

variable {ι ν : Type}

def reduce (x : ι → ℤ) : ι → ZMod 2 := fun i => (x i : ZMod 2)

theorem reduce_surjective : Function.Surjective (reduce (ι := ι)) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x,funext hx⟩

theorem reduce_zero (x : ι → ℤ) : reduce x = 0 ↔ ∃ y, x = y + y := by
  constructor
  · intro hx
    have hdiv (i : ι) : (2 : ℤ) ∣ x i := by
      have hi : (x i : ZMod 2) = 0 := congrFun hx i
      simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
    choose y hy using hdiv
    exact ⟨y,funext fun i => (hy i).trans (two_mul _)⟩
  · rintro ⟨y,rfl⟩
    funext i
    change ((y i+y i : ℤ) : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      ⟨y i, by rw [Nat.cast_ofNat,two_mul]⟩

theorem reduce_mulVec [Fintype ν] (M : Matrix ι ν ℤ) (x : ν → ℤ) :
    (M.map (Int.castRingHom (ZMod 2))).mulVecLin (reduce x) = reduce (M.mulVecLin x) := by
  funext i
  change (∑ j, (M i j : ZMod 2) * (x j : ZMod 2)) = ((∑ j, M i j * x j : ℤ) : ZMod 2)
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => (Int.cast_mul _ _).symm

/-- If NM is twice the identity over the integers, the mod-two kernel
of M is contained in the image of N. -/
theorem lift_kernel [Fintype ι] [Fintype ν] [DecidableEq ν] (M : Matrix ι ν ℤ)
    (N : Matrix ν ι ℤ) (h : N*M = Matrix.diagonal (fun _ => 2)) :
    LinearMap.ker (M.map (Int.castRingHom (ZMod 2))).mulVecLin ≤
      LinearMap.range (N.map (Int.castRingHom (ZMod 2))).mulVecLin := by
  intro x hx
  obtain ⟨x,rfl⟩ := reduce_surjective x
  rw [LinearMap.mem_ker,reduce_mulVec,reduce_zero] at hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨reduce y,?_⟩
  rw [reduce_mulVec]
  have he : N.mulVecLin y = x := by
    have hsum := congrArg N.mulVecLin hy
    rw [map_add,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,h] at hsum
    funext i
    have hi := congrFun hsum i
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,Pi.add_apply] at hi
    omega
  rw [he]

theorem rank_sum_iff {L U V W : Type} [Field L] [AddCommGroup U] [Module L U]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W] [Module.Finite L V]
    (f : U →ₗ[L] V) (g : V →ₗ[L] W) :
    Module.finrank L (LinearMap.range g) + Module.finrank L (LinearMap.range f) =
        Module.finrank L V + Module.finrank L (LinearMap.range (g.comp f)) ↔
      LinearMap.ker g ≤ LinearMap.range f := by
  have h := (g.comp f.range.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,← LinearMap.range_comp,LinearMap.ker_comp] at h
  have hk : (LinearMap.ker g).comap f.range.subtype =
      (LinearMap.ker g ⊓ f.range).comap f.range.subtype := by
    ext x
    exact ⟨fun hx => ⟨hx,x.property⟩,fun hx => hx.1⟩
  rw [hk,(Submodule.comapSubtypeEquivOfLe (show LinearMap.ker g ⊓ f.range ≤ f.range
    from inf_le_right)).finrank_eq] at h
  have hg := g.finrank_range_add_finrank_ker
  constructor
  · intro hr
    apply inf_eq_left.mp
    exact Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  · intro hl
    rw [inf_eq_left.mpr hl] at h
    omega

end CharTwo.OrbitLattice
