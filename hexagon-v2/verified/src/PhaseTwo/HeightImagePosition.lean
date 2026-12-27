import PhaseTwo.HeightImageEvaluation
import LeviCheck.Sections

/-! # Compatible positive systems and the extension of retained self-dual weights -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open CharTwo.Highest

structure Standard (ι : H.Hom G) (e : F.P ≃ₗ[ℤ] P.P) (d : F.Data) (u : P.Data) : Prop where
  torus : Matches ι e
  positive : ∀ a ∈ d.roots, e a ∈ u.roots
  place : ∀ (p : d.RootGroups) (q : u.RootGroups), LeviCheck.RootPlacement ι p q

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {d : F.Data} {u : P.Data}

theorem standard (redH : H.Reductive) (redG : G.Reductive) (hι : IsLevi ι) (d : F.Data) :
    ∃ (P : G.Flag) (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P), Standard ι e d u := by
  obtain ⟨P,u,e,_,h,hf,hp⟩ := LeviCheck.Position.position_by_line redH redG ι hι d
  have pos (a) (ha : a ∈ d.roots) := ((hf a).mp ha).1
  refine ⟨P,u,e,h,pos,fun p q => ⟨fun t => ⟨_,(h t).symm⟩,fun a ha hs =>
    ⟨e a,pos a ha,LeviCheck.Position.simple_of_face hf hp hs,?_⟩⟩⟩
  exact LeviCheck.Position.parameter_pair redG h p q a ha (pos a ha)

theorem Standard.upper (h : Standard ι e d u) (redH : H.Reductive) (redG : G.Reductive)
    {z : H.Point K} (hz : z ∈ F.U) : ι.point z ∈ P.U := by
  let p := (d.orderSectionData redH).parameters
  rw [(u.radicals redG).1]
  let M := (P.T.rising u.twiceRho).toSubmonoid.comap (ι.point (R := K))
  change z ∈ M
  refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.upper hz)
  rintro _ ⟨a,ha,x,rfl⟩
  have hp := (u.index_geometry redG).1.positive _ (h.positive a ha)
  exact ((LeviCheck.Position.push_parameter h.torus (p.root a ha).plus rfl).contracted _ hp x).rising

omit [Algebra.FiniteType K A] in
/-- A translate of a dominant character by a normalizer with the same
height is unchanged. The top-order jet bound forces evaluation at the
identity to be nonzero, which identifies the two weights. -/
theorem normalizer_top (redG : G.Reductive) {a : P.P} (ha : u.Dominant a)
    {n : G.Point K} {w : Module.End ℤ P.P}
    (hn : P.Implements n w) (hh : u.height (w a) = u.height a) : w a = a := by
  let p := u.orderSectionData redG
  let x := principalMinor redG P u a ha
  have hx : P.Minor a x := principalMinor_spec redG P u a ha
  have hw : x ∈ u.weights.eig G.regularL a := by
    rintro _ ⟨t,rfl⟩
    change _ = P.T.χ a (P.T.τ t) • x
    rw [P.T.χ_apply]
    exact principalMinor_left_torus redG P u ha t
  let y := G.regularL n x
  have hy : y ∈ u.inducedSpace a := u.inducedSpace_stable _ n _ (hx.induced p.separates)
  have ht : y ∈ u.weights.eig G.regularL (w a) := hn.weight hw
  have hne : y ≠ 0 := by
    intro he
    have h := congrArg (G.regularL n⁻¹) he
    dsimp only [y] at h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at h
    exact hx.nonzero h
  let f : u.nabla a := ⟨G.regular y,u.mem_inducedSpace.mp hy⟩
  apply section_at_identity (d := u) (f := f)
  · intro t h
    apply Subtype.ext
    funext g
    change G.regular y (t⁻¹*g) = u.weights.χ (w a) t • G.regular y g
    rw [← G.regular_left,ht t h,map_smul,Pi.smul_apply]
  intro hzero
  change G.regular y 1 = 0 at hzero
  rw [G.regular_one] at hzero
  have hle := inducedSpace_eig_order p.big (p.parameters.contracts p.positive) hy ht hne
    (n := 1) (by rw [pow_one,G.mem_m]; exact hzero)
  omega

omit [Algebra.FiniteType K A] in
theorem self_dual (redG : G.Reductive) (h : Matches ι e)
    (i : d.Λ) (hd : u.Dominant (e i.val)) : e i.val ∈ u.Λ := by
  obtain ⟨m,_,hm⟩ := d.longest
  obtain ⟨n,_,hn⟩ := u.longest
  let w := u.w₀.toLinearMap * (e.symm.trans (d.w₀.trans e)).toLinearMap
  have hmw : P.Implements (n * ι.point m) w :=
    Implements.mul hn (h.push (w := d.w₀) (n := m) hm)
  have hw : w (e i.val) = -u.w₀ (e i.val) := by
    have he : d.w₀ i.val = -i.val := by
      simpa only [neg_neg] using congrArg Neg.neg ((d.mem_Λ _).mp i.property).1.symm
    change u.w₀ (e (d.w₀ (e.symm (e i.val)))) = _
    rw [e.symm_apply_apply,he,map_neg,map_neg]
  let p := u.orderSectionData redG
  have hh : u.height (w (e i.val)) = u.height (e i.val) := by
    rw [hw,show u.height (-u.w₀ (e i.val)) = -u.height (u.w₀ (e i.val)) from neg_pair _ _,
      p.opposes.reverses p.representative,neg_neg]
  exact (u.mem_Λ _).mpr ⟨(normalizer_top redG hd hmw hh).symm.trans hw,hd⟩

theorem Standard.label (h : Standard ι e d u) (redH : H.Reductive) (redG : G.Reductive)
    (hi : ι.ClosedImmersion) (i : d.Λ) (hr : Retained d u e i.val) :
    ∃ j : u.Λ, e i.val = j.val ∧ d.height i.val = u.height j.val := by
  have hd : u.Dominant (e i.val) := by
    intro b hb
    by_cases hm : b ∈ d.roots.image (imageRoot u e)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      rw [imageRoot,ite_eq_left (h.positive _ ha),
        (u.reflection _ (h.positive _ ha)).unique (push_coroot h.torus (d.reflection _ ha)),
        transpose]
      exact i.property.2 a ha
    have hz := (absolute_equal redH redG hi h.torus d u i.val).mp
      ((retained_iff redH redG hi h.torus d u _).mp hr) b (Finset.mem_sdiff.mpr ⟨hb,hm⟩)
    exact hz.ge
  refine ⟨⟨_,self_dual redG h.torus i hd⟩,rfl,?_⟩
  exact ((retained_height redH redG hi h.torus d u i.val).mpr ⟨i.property.2,hr⟩).trans
    ((absolute_eq_iff u _).mpr hd)


end
end PhaseTwo.HeightImage
