import CharTwo.SymbolOrbitRanksBase

/-! # The cascade matrices in both orders over the integers -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

theorem orbitOpp_rank (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (d.orbitOpp L)) = d.t₀ :=
  OrbitLattice.rank_mod_two d.orbitOppZ L

namespace Expansion
variable {d} (e : d.Expansion) (hw : d.InvolutiveLongest)

include e in
theorem orbit_matrix : d.orbitCorootZ * d.orbitRootZ = d.orbitOppZᵀ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.transpose_apply,d.orbitOppZ_apply,e _,Finset.sum_apply]
  have hp (a : F.Y) : Lattice.pair (Pi.single i 1) a = a i := by
    rw [Lattice.pair,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Pi.single_eq_same,one_mul]
    exact fun k _ hk => by rw [Pi.single_eq_of_ne hk,zero_mul]
  simp only [hp,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_coe_sort d.cascade (fun b => d.coroot b i * b j)

include e hw in
theorem orbit_diagonal :
    d.orbitRootZ * d.orbitCorootZ = Matrix.diagonal (fun _ => (2 : ℤ)) := by
  ext i j
  rw [Matrix.mul_apply]
  change Lattice.pair i.val (d.coroot j.val) = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,(d.reflection _ (d.recursion.subset i.property)).1]
  rw [Matrix.diagonal_apply_ne _ hij,e.orthogonal hw i.property j.property
    (fun he => hij (Subtype.ext he))]

include e in
theorem orbit_transpose (L : Type) [Field L] :
    (d.orbitPsi L).comp (d.orbitAlpha L) = ((d.orbitOppZ.map (Int.castRingHom L))ᵀ).mulVecLin := by
  rw [orbitPsi,orbitAlpha,← Matrix.mulVecLin_mul,← Matrix.map_mul,e.orbit_matrix]
  rfl

theorem orbit_rank (_e : d.Expansion) (_hw : d.InvolutiveLongest) (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range (d.orbitOpp L)) = d.t₀ := d.orbitOpp_rank L

include e hw in
theorem orbit_torus_rank (L : Type) [Field L] [CharP L 2] :
    Module.finrank L (LinearMap.range ((d.orbitPsi L).comp (d.orbitAlpha L))) = d.t₀ := by
  rw [e.orbit_transpose]
  exact (Matrix.rank_transpose _).trans (e.orbit_rank hw L)

end Expansion
end CharTwo.AffineGroup.Flag.Data
