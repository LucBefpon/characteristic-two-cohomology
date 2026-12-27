import CharTwo.LocalTorusFixed

/-!
# Existence of opposite Borel subgroups at a given torus

If a Borel contains the positive contracted product, intersecting
the big cell with its translates by that Borel reduces equality
to the negative intersection theorem. The same argument with the
reverse sign gives the opposite Borel.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
    {π : Action K (G.Point K) V} {D : Set V} {η : Lattice r}

theorem half_borel (s : T.testWeights.Split π) (h : T.StructureCriteria) (red : G.Reductive)
    (hr : T.RegularLine η) (ho : T.Orders s η) (hd : LineOrbit π D) : G.Borel (T.half η) := by
  let := red.domain
  obtain ⟨B,hB,hp⟩ := (T.half_solvable η).in_borel
  have hv : SubgroupDirections (⊤ : Subgroup (G.Point K)) (T.cell η) :=
    ⟨fun _ _ => Subgroup.mem_top _,fun x _ => T.cell_directions h.self hr red x⟩
  have hle : B ≤ T.half η := by
    intro g hg
    obtain ⟨_,⟨p,hp',q,hq,rfl⟩,_,⟨x,hx,y,hy,rfl⟩,he⟩ := hv.translate
      (red.connected K) (T.cell_parametrized η) (show g ∈ (⊤ : Subgroup (G.Point K)) from Subgroup.mem_top _)
    dsimp only at he
    have heq : p⁻¹*g*x = q*y⁻¹ := by
      rw [mul_assoc,← mul_left_inj y,inv_mul_cancel_right,mul_assoc,mul_assoc,← he,
        inv_mul_cancel_left]
    have hm : p⁻¹*g*x ∈ B := B.mul_mem (B.mul_mem (B.inv_mem (hp hp')) hg) (hp hx)
    have hn : p⁻¹*g*x ∈ T.half (-η) := by
      rw [heq]
      exact (T.half (-η)).mul_mem hq ((T.half (-η)).inv_mem hy)
    have ht := T.negative_in_torus s h red hr ho hB hp hd hm hn
    exact ((T.half η).mul_mem_cancel_left ((T.half η).inv_mem hp')).mp
      (((T.half η).mul_mem_cancel_right hx).mp (T.torus_half η ht))
  rwa [show T.half η = B from le_antisymm hp hle]

theorem opposite_pair (h : T.StructureCriteria) (red : G.Reductive) :
    ∃ B C : Subgroup (G.Point K), G.Borel B ∧ G.Borel C ∧ B ⊓ C = T.τ.range := by
  let := red.domain
  obtain ⟨W,_,_,ρ,D,hD⟩ := G.lineOrbit_exists
  let := hD.finite
  let s := T.split_regular hD.regular
  obtain ⟨η,hr,ho⟩ := T.regular_line_exists s
  exact ⟨_,_,T.half_borel s h red hr ho hD,
    T.half_borel s h red (T.reverse_regular hr) (T.reverse_orders s ho) hD,
    T.half_intersection η⟩

theorem flag_exists (ht : T.Maximal) (h : T.StructureCriteria) (red : G.Reductive) :
    Nonempty G.Flag := by
  obtain ⟨B,C,hB,hC,he⟩ := T.opposite_pair h red
  exact ⟨⟨r,T,ht,B,C,hB,hC,he⟩⟩

end
end CharTwo.AffineGroup.Torus
