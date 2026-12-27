import PhaseTwo.RepConnected

/-!
# The two factors of the Borel stabilizer

The torus and upper unipotent factors centralize the representative
separately. The fixed torus on points is the image of the norm map.
Its connectedness uses surjectivity of squaring in characteristic two.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}


variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem fixed_iff {g : G.Point K} :
    g ∈ Subgroup.centralizer ({n} : Set (G.Point K)) ↔ n⁻¹ * g * n = g := by
  rw [Subgroup.mem_centralizer_singleton_iff,Commute,SemiconjBy,mul_assoc]
  exact ⟨fun h => by rw [h,inv_mul_cancel_left],fun h => by
    simpa only [mul_inv_cancel_left] using congrArg (n * ·) h⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem conjugated_torus (hn : F.Implements n w.toLinearMap)
    {t : G.Point K} (ht : t ∈ F.T.τ.range) : n⁻¹ * t * n ∈ F.T.τ.range := by
  obtain ⟨s,rfl⟩ := ht
  obtain ⟨u,hu,_⟩ := hn s
  exact ⟨u,hu.symm⟩

theorem split_centralizer (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap)
    {b : G.Point K} (hb : b ∈ Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus) :
    ∃ t ∈ F.T.τ.range, ∃ u ∈ F.U, b = t * u ∧
      t ∈ Subgroup.centralizer ({n} : Set (G.Point K)) ∧
      u ∈ Subgroup.centralizer ({n} : Set (G.Point K)) := by
  obtain ⟨hc,hp⟩ := hb
  rw [(d.halves red).1] at hp
  obtain ⟨t,ht,u,hu,rfl⟩ := F.T.half_mem.mp hp
  have hu' : u ∈ F.U := by rw [(d.radicals red).1]; exact hu
  have hn' := conjugated_torus hn ht
  let v := n⁻¹ * u * n
  have he : (n⁻¹ * t * n) * v = t * u := by
    rw [← fixed_iff.mp hc]
    simp only [v,mul_assoc,mul_inv_cancel_left]
  have hv : v ∈ F.U := by
    apply unipotents_conj (t := n) hu'
    exact (F.plus.mul_mem_cancel_left (F.torus_plus hn')).mp
      (he.symm ▸ F.plus.mul_mem (F.torus_plus ht) hu'.1)
  have hv' : v ∈ F.T.rising d.twiceRho := by rw [← SetLike.mem_coe,← (d.radicals red).1]; exact hv
  have hc' : v * u⁻¹ ∈ F.T.τ.range := by
    apply (F.T.τ.range.mul_mem_cancel_left hn').mp
    rw [← mul_assoc,he,mul_inv_cancel_right]
    exact ht
  have hru : v * u⁻¹ ∈ F.U := by
    rw [(d.radicals red).1]
    exact (F.T.rising d.twiceRho).mul_mem hv' ((F.T.rising d.twiceRho).inv_mem hu)
  have hvu : v = u := mul_inv_eq_one.mp (F.T.no_unipotent hc' hru.2)
  rw [hvu] at he
  exact ⟨t,ht,u,hu',rfl,fixed_iff.mpr (mul_right_cancel he),fixed_iff.mpr hvu⟩

omit [Algebra.FiniteType K A] in
theorem torus_in_component (hn : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    {t : G.Point K} (ht : t ∈ F.T.τ.range)
    (hc : t ∈ Subgroup.centralizer ({n} : Set (G.Point K))) :
    t ∈ neutral (Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus) := by
  let norm (y : G.Point K) := y * (n⁻¹ * y * n)
  have hS : G.Connected (norm '' (F.T.τ.range : Set (G.Point K))) := by
    let p := G.generic * ((base A n)⁻¹ * G.generic * base A n)
    have h (x : G.Point K) : Point.extend x.eval p = norm x := by
      simp only [p,map_mul,map_inv,extend_generic,extend_base]
      rfl
    simpa only [h] using Hull.connected_image F.T.connected_points p
  have hc' (y : G.Point K) (hy : y ∈ F.T.τ.range) :
      norm y ∈ Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus := by
    have hz := conjugated_torus hn hy
    refine ⟨fixed_iff.mpr ?_,F.torus_plus (F.T.τ.range.mul_mem hy hz)⟩
    have h2 : n * n = 1 := by
      conv_lhs => lhs; rw [← hi]
      exact inv_mul_cancel _
    have hf : n⁻¹ * (n⁻¹ * y * n) * n = y := by
      rw [hi,← mul_assoc,← mul_assoc,h2,one_mul,mul_assoc,h2,mul_one]
    have e : n⁻¹ * norm y * n = (n⁻¹ * y * n) * y := by
      dsimp only [norm]
      rw [← conjugate_at,map_mul,conjugate_at,conjugate_at,hf]
    rw [e]
    change _ = y * (n⁻¹ * y * n)
    generalize n⁻¹ * y * n = z at hz ⊢
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    rw [← map_mul,mul_comm,map_mul]
  obtain ⟨s,hs,hs'⟩ := F.T.pow_surjective (M := 2) (by decide) ht
  have hfix : n⁻¹ * s * n = s := by
    apply torus_square_injective F.T (conjugated_torus hn hs) hs
    rw [← conjugate_at,← map_pow,hs',conjugate_at,fixed_iff.mp hc]
  apply subset_neutral _ hS ⟨1,F.T.τ.range.one_mem,by simp [norm]⟩
      (show t ∈ norm '' (F.T.τ.range : Set (G.Point K)) from
        ⟨s,hs,by dsimp only [norm]; rw [hfix,← sq,hs']⟩)
  rintro _ ⟨y,hy,rfl⟩
  exact hc' y hy


end PhaseTwo.Rep
