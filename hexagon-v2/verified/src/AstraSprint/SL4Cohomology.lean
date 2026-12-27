import AstraSprint.SL4Differential

/-!
Compute the two cohomology dimensions by rank-nullity, checking that an exact
homogeneous polynomial has a homogeneous primitive. Transport through the graded
isomorphism of restricted Lie cohomology already proved for g₂ and SL₄.
-/
namespace CharTwo.AstraSprint.SL4
noncomputable section
open MvPolynomial G2SL4
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type) [Field K]

/-- Rank-nullity twice on the polynomial model of a quadratic differential. -/
theorem piece_rank (D : Differential K (Q K)) (hD : Vertex.Quadratic D) (q : ℕ)
    [Module.Finite K (layer K (q+1))] :
    Module.finrank K (D.piece (layer K (q+1))) +
      Module.finrank K ((layer K q).map D.d.toLinearMap) +
      Module.finrank K ((layer K (q+1)).map D.d.toLinearMap) =
      Module.finrank K (layer K (q+1)) := by
  let d := D.d.toLinearMap.domRestrict (layer K (q+1))
  let z : d.ker →ₗ[K] D.cycles :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := D.cls.toLinearMap.comp z
  have hr : f.range = D.piece (layer K (q+1)) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨z x, x.val.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨⟨x.val, hx⟩, x.property⟩, rfl⟩
  let v := (D.cycles.val.toLinearMap.comp z).domRestrict f.ker
  have hv : Function.Injective v := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Subtype.ext he))
  have hk : v.range = (layer K q).map D.d.toLinearMap := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      have hex : D.cls (z x.val) = 0 := x.property
      have hdeg : Vertex.Hom (↑(q+1 : ℕ)) (z x.val).val :=
        Vertex.hom_nat.mpr x.val.val.property
      obtain ⟨p, hp, hdp⟩ := hD.primitive hdeg (D.cls_eq_zero_iff.mp hex)
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hp
      exact ⟨p, Vertex.hom_nat.mp hp, hdp⟩
    · rintro ⟨p, hp, rfl⟩
      let x : d.ker := ⟨⟨D.d p, hD.graded hp⟩, D.sq p⟩
      have hx : x ∈ f.ker := D.exact_zero p
      exact ⟨⟨x, hx⟩, rfl⟩
  have hfk := LinearMap.finrank_range_of_inj hv
  rw [hk] at hfk
  have hf := LinearMap.finrank_range_add_finrank_ker (K := K) (V := d.ker) (V₂ := D.H) f
  rw [hr, ← hfk] at hf
  have hd := d.finrank_range_add_finrank_ker
  have hrd : d.range = (layer K (q+1)).map D.d.toLinearMap :=
    LinearMap.range_domRestrict _ _
  rw [hrd] at hd
  rw [hf, add_comm, hd]

variable [CharP K 2]

/-- In the concrete Chevalley restricted Lie algebra over any field of
characteristic two, the dimensions of cohomology in degrees 2 and 4 are 21 and 168. -/
theorem g2_dimensions :
    Module.finrank K ((g2D K).piece (layer K 2)) = 21 ∧
    Module.finrank K ((g2D K).piece (layer K 4)) = 168 := by
  have h2 : Module.finrank K (layer K 2) = 105 :=
    (layer_rank K (by decide : 2 < 6) (by rw [source_two]; decide)).trans source_two
  have h4 : Module.finrank K (layer K 4) = 2380 :=
    (layer_rank K (by decide : 4 < 6) (by rw [source_four]; decide)).trans source_four
  have aux (q : ℕ) (hn : 0 < Module.finrank K (layer K (q+1))) :
      Module.finrank K ((g2D K).piece (layer K (q+1))) +
        Module.finrank K (image K q) + Module.finrank K (image K (q+1)) =
        Module.finrank K (layer K (q+1)) := by
    let := Module.finite_of_finrank_pos hn
    exact piece_rank K _ (quadratic K) q
  have hc2 := aux 1 (by rw [show 1+1 = 2 by rfl, h2]; decide)
  have hc4 := aux 3 (by rw [show 3+1 = 4 by rfl, h4]; decide)
  rw [show 1+1 = 2 by rfl, rank_d1, rank_d2, h2] at hc2
  rw [show 3+1 = 4 by rfl, rank_d3, rank_d4, h4] at hc4
  omega

attribute [local instance] G2SL4.SL4.finite_type

theorem g2_sl4_rank (q : ℕ) :
    Module.finrank K ((g2D K).piece (layer K q)) =
    Module.finrank K ((G2SL4.SL4.group K).Hq q) := by
  let e := (cohomG2ToSl4 K).toLinearEquiv
  have h : ∀ x, e x ∈ (G2SL4.SL4.group K).Hq q ↔ x ∈ (g2D K).piece (layer K q) :=
    cohomG2ToSl4_degree K q
  exact (e.submoduleMap _).finrank_eq.trans (by
    have he : ((g2D K).piece (layer K q)).map e.toLinearMap =
        (G2SL4.SL4.group K).Hq q := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (h y).mpr hy
      · intro hx
        exact ⟨e.symm x, (h _).mp (by rwa [e.apply_symm_apply]), e.apply_symm_apply x⟩
    rw [he])

/-- Both missing numerical inputs of the original SL₄ Poincaré theorem,
without algebraic closure. -/
theorem dimensions :
    Module.finrank K ((G2SL4.SL4.group K).Hq 2) = 21 ∧
    Module.finrank K ((G2SL4.SL4.group K).Hq 4) = 168 := by
  rw [← g2_sl4_rank, ← g2_sl4_rank]
  exact g2_dimensions K

end
end CharTwo.AstraSprint.SL4
