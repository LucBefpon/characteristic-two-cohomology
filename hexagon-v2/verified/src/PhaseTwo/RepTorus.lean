import PhaseTwo.RepBruhat

/-!
# The full centralizer of the maximal torus on points

If a point centralizes the torus, translate the dense open
product of opposite half subgroups by that point. Their overlap expresses
the point as a product in the same cell. The two half factors then have
polynomial limits at both zero and infinity, so both lie in the torus.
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

open Polynomial
open scoped Pointwise

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem opposite_constant {r : ℕ} (T : G.Torus r) {μ : CharTwo.Lattice r}
    {g p q : G.Point K} (hg : ∀ z, T.flow μ z g = g)
    (hp : p ∈ T.half μ) (hq : q ∈ T.half (-μ)) (he : p = g * q) :
    p ∈ T.τ.range := by
  obtain ⟨t,ht,ht'⟩ := T.half_limit hp
  obtain ⟨_,_,hs'⟩ := T.half_limit hq
  have h : p = t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨f,hf,ef⟩ := ht' a
    obtain ⟨k,_,ek⟩ := hs' (G.regularL g⁻¹ a)
    have hn : f.natDegree = 0 := by
      by_cases hz : f = 0
      · rw [hz,natDegree_zero]
      have hd := poly_reciprocal_degree (m := 0) (q := k) hz (fun z => by
        rw [ef,ek,T.flow_reverse,zpow_zero,Units.val_one,one_mul,he,map_mul,hg,
          ← G.regular_apply (G.regularL g⁻¹ a),G.regular_left,inv_inv,G.regular_apply])
      omega
    have h₁ := ef 1
    rw [T.flow_one] at h₁
    rw [← h₁,← hf,eq_C_of_natDegree_eq_zero hn,eval_C,eval_C]
  rwa [h]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem fixed_cell {r : ℕ} (T : G.Torus r) {μ : CharTwo.Lattice r}
    {g : G.Point K} (hg : ∀ z, T.flow μ z g = g) (hc : g ∈ T.cell μ) : g ∈ T.τ.range := by
  obtain ⟨p,hp,q,hq,he⟩ := hc
  have he' : p = g * q⁻¹ := by rw [← he,mul_inv_cancel_right]
  have hp' := opposite_constant T hg hp ((T.half _).inv_mem hq) he'
  have hg' (z : Kˣ) : T.flow (-μ) z g⁻¹ = g⁻¹ := by
    have h := T.flow_reverse μ z⁻¹
    rw [inv_inv] at h
    rw [h,map_inv,hg]
  have hq' := opposite_constant T hg' ((T.half _).inv_mem hq)
    (show p ∈ T.half (- -μ) by rw [neg_neg]; exact hp) (by rw [he',inv_mul_cancel_left])
  exact he ▸ T.τ.range.mul_mem hp' (T.τ.range.inv_mem_iff.mp hq')

theorem fixed_regular {r : ℕ} (red : G.Reductive) (T : G.Torus r)
    (hs : T.SelfCentralizing) {μ : CharTwo.Lattice r} (hr : T.RegularLine μ)
    {g : G.Point K} (hc : ∀ t, g * T.τ t = T.τ t * g) : g ∈ T.τ.range := by
  let := red.domain
  have hg (z : Kˣ) : T.flow μ z g = g := by
    rw [T.flow_eq,← hc,mul_inv_cancel_right]
  have hd := T.cell_directions hs hr red
  obtain ⟨_,⟨p,hp,q,hq,rfl⟩,_,⟨x,hx,y,hy,rfl⟩,he⟩ :=
    (T.cell_parametrized μ).translate (red.connected K)
      (fun _ => ⟨fun hz _ _ => by rw [hd.dense hz,map_zero],
        fun hz _ _ => hz _ (Subgroup.mem_top _)⟩) (Subgroup.mem_top g)
  obtain ⟨t,ht,u,hu,rfl⟩ := T.half_mem.mp hx
  have hu' := reverse_rising T (g := g⁻¹) (μ := μ) (fun z => by rw [map_inv,hg]) hu
  rw [inv_inv] at hu'
  have ht' : g * t * g⁻¹ ∈ T.τ.range := by
    obtain ⟨s,rfl⟩ := ht
    exact ⟨s,by rw [hc,mul_inv_cancel_right]⟩
  have hx' : g * (t * u) * g⁻¹ ∈ T.half μ := by
    have h := (T.half μ).mul_mem (T.torus_half _ ht') (T.rising_half _ hu')
    simpa only [mul_assoc,inv_mul_cancel_left] using h
  apply fixed_cell T hg
  refine ⟨_,(T.half μ).mul_mem ((T.half μ).inv_mem hx') hp,
    _,(T.half (-μ)).mul_mem hq ((T.half (-μ)).inv_mem hy),?_⟩
  dsimp only at he ⊢
  rw [mul_assoc _ p,← mul_assoc p,he]
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel,inv_mul_cancel,mul_one]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem regular_line (hs : d.RootSupport) : F.T.RegularLine d.twiceRho := by
  intro i hi v hv hw
  rcases hs i hi v hv hw with h|h
  · exact (hs.positive _ h).ne'
  have hn := hs.positive _ h
  rw [height,neg_pair] at hn
  omega

theorem torus_of_id (red : G.Reductive) (d : F.Data) {n : G.Point K}
    (hn : F.Implements n 1) : n ∈ F.T.τ.range := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply fixed_regular red F.T rank.central (regular_line rank.support)
  intro t
  obtain ⟨u,hu,he⟩ := hn t
  have h : t = u := Lattice.character_separates_points (fun i => he i)
  rw [← h] at hu
  calc
    n * F.T.τ t = n * (n⁻¹ * F.T.τ t * n) := congrArg (n * ·) hu.symm
    _ = F.T.τ t * n := by simp only [mul_assoc,mul_inv_cancel_left]

theorem normalizer_compare (red : G.Reductive) (d : F.Data)
    {n m : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hm : F.Implements m w.toLinearMap) : n * m⁻¹ ∈ F.T.τ.range := by
  have h := hn.mul hm.inv_equiv
  have he : w.toLinearMap * w.symm.toLinearMap = 1 :=
    LinearMap.ext fun i => w.apply_symm_apply i
  rw [he] at h
  exact torus_of_id red d h

end PhaseTwo.Rep
