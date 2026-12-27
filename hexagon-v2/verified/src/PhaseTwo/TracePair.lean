import PhaseTwo.TraceMinor

/-!
# A torus-fixed square root of the product of opposite extremal vectors
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {v y z : A}

omit [CharP K 2] [IsAlgClosed K] in
theorem eigen_mul {α β : F.P} (hv : Eigen F α v) (hy : Eigen F β y) :
    Eigen F (α+β) (v*y) := by
  intro t
  rw [show G.regularR (F.T.τ t) (v*y) = G.regularR (F.T.τ t) v * G.regularR (F.T.τ t) y
    from map_mul (G.rightPull _) _ _,hv,hy,smul_mul_assoc,mul_smul_comm,smul_smul,
    character_add,Units.val_mul]

omit [CharP K 2] [IsAlgClosed K] in
theorem longest_eigen (o : d.Opposes) (hi : F.Implements p.n d.w₀.toLinearMap)
    (hv : Eigen F d.rootSum v) : Eigen F (-d.rootSum) (G.regularR p.n v) := by
  intro t
  obtain ⟨u,hu,he⟩ := hi t
  have ht : F.T.τ t * p.n = p.n * F.T.τ u := by rw [← hu,← mul_assoc,mul_inv_cancel_left]
  have hsum : d.w₀ d.rootSum = -d.rootSum := neg_injective (by rw [neg_neg];exact o.sum_fixed.symm)
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,hv,map_smul,← he,← hsum]
  rfl

theorem longest_mem (hs : p.RootSpaces) (sep : G.separating)
    (o : d.Opposes) (hi : F.Implements p.n d.w₀.toLinearMap)
    (hu : Upper F v) (hv : Eigen F d.rootSum v) :
    G.regularR p.n v ∈ d.inducedSpace d.rootSum := by
  apply (induced_iff sep).mpr
  refine ⟨longest_eigen o hi hv,fun u h => ?_⟩
  have he : u*p.n = p.n*(p.n⁻¹*u*p.n) := by group
  rw [← mul_apply_eq_comp,← map_mul,he,map_mul,mul_apply_eq_comp,hu _ (hs.lower h)]

variable [Algebra.FiniteType K A]

theorem torus_root (red : G.Reductive) (hs : p.RootSpaces) (hrank : d.RootRank)
    (o : d.Opposes) (hi : F.Implements p.n d.w₀.toLinearMap)
    (hv : Eigen F d.rootSum v) (hd : RootConstant F v) :
    ∃ z, z^2 = v*G.regularR p.n v ∧ Eigen F 0 z := by
  let y := G.regularR p.n v
  have sep := G.separating_of_smooth red.smooth
  have hdy : RootConstant F y := hd.longest (hs.support.strong p).n_inv hi
  have h0 : Eigen F 0 (v*y) := by
    simpa only [add_neg_cancel] using eigen_mul hv (longest_eigen o hi hv)
  have hkill {α : F.P} (hα : α ≠ 0) {w : G.lie} (hw : F.T.Weight α w) :
      field G w (v*y) = 0 := by
    rw [field_product,hdy hα hw,hd hα hw,mul_zero,mul_zero,zero_add]
  have nz (α : F.P) (hα : α ∈ d.roots) : α ≠ 0 := by
    intro h
    have hp := hs.support.positive α hα
    rw [h,d.height_zero] at hp
    exact lt_irrefl _ hp
  have hk := hs.kills hrank.central
    (fun w hw => by rw [h0.tangent sep hw,F.T.dChar_zero hw,zero_smul])
    (fun α hα => hkill (nz α hα) (p.root α hα).plus.vector_weight)
    (fun α hα => hkill (neg_ne_zero.mpr (nz α hα)) (p.root α hα).minus.vector_weight)
  obtain ⟨z,hz⟩ := (mem_squares_iff (K := K) _).mp (smooth_square sep red.smooth hk)
  let := red.domain
  let := G.coordinate_char
  refine ⟨z,hz,fun t => ?_⟩
  rw [character_zero,Units.val_one,one_smul]
  apply frobenius_inj A 2
  change (G.rightPull (F.T.τ t) z)^2 = z^2
  rw [← map_pow,hz]
  change G.regularR (F.T.τ t) (v*y) = v*y
  simpa only [character_zero,Units.val_one,one_smul] using h0 t

end
end PhaseTwo.Trace
