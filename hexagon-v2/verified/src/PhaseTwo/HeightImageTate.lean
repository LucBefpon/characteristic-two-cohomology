import PhaseTwo.HeightImageExact

/-! # Nonzero restriction of the top Tate weight line -/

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

open CharTwo.Highest CharTwo.Symbol Frontier.Tate
open CharTwo.Extension.WeylInvolutions

theorem tate_class_action (a : fixedRing G.σ.toRingHom) (g : G.Point K) (c : K)
    (ha : G.conjugation.act g a.val = c • a.val) :
    G.tateAction.act g (Symbol.cls _ a) = c • Symbol.cls _ a := by
  have he : G.fixedAction.act g a = c • a := by
    apply Subtype.ext
    change Inversion.fixedIncl G.σ (G.fixedAction.act g a) = Inversion.fixedIncl G.σ (c • a)
    rw [← AlgebraAction.Equivariant.on_act G.fixed_action_equivariant, map_smul]
    exact ha
  change G.tateAction.act g (clsAlg K G.σ.toRingHom a) = c • clsAlg K G.σ.toRingHom a
  rw [AlgebraAction.Equivariant.on_act G.tate_action_equivariant, he, map_smul]

theorem pull_class_ne [CharP K 2] (ι : H.Hom G) (a : fixedRing G.σ.toRingHom)
    (n : H.Point K) (hn : n ^ 2 = 1) (ha : (ι.point n).eval a.val ≠ 0) :
    ι.pullT (Symbol.cls _ a) ≠ 0 := by
  have hni : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by simpa [sq] using hn)
  intro hz
  obtain ⟨b,hb⟩ := (Symbol.cls_eq_zero_iff (mapFixed ι.pull.toRingHom ι.inv a)).mp hz
  change b + H.σ b = ι.pull a.val at hb
  apply ha
  rw [Hom.point_eval, ← hb, map_add, ← Point.inv_eval, hni, CharTwo.add_self_eq_zero]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {d : F.Data} {u : P.Data} (redH : H.Reductive) (redG : G.Reductive)
    (h : Matches ι e) (i : d.Λ) (j : u.Λ) (he : e i.val = j.val)

include h he redH redG

theorem extremal_on_levi (r : d.CascadeParameters) (s : u.CascadeParameters) :
    (ι.point r.n).eval (extremalCoeff redG P u s j.val j.property.2) ≠ 0 := by
  have hm := h.push (w := d.w₀) (n := r.n) (r.formulas redH).representative
  have hn : (ι.point r.n)⁻¹ = (ι.point r.n) := by
    rw [← map_inv,inv_eq_of_mul_eq_one_right (by simpa [sq] using (r.manuscript redH).1 :
      r.n*r.n = 1)]
  apply extremal_nonzero redG s j
  intro t
  obtain ⟨z,hz,hwt⟩ := hm t
  refine ⟨z,by rw [hn] at hz ⊢; exact hz,?_⟩
  have hw : d.w₀ i.val = -i.val := by
    simpa only [neg_neg] using congrArg Neg.neg ((d.mem_Λ _).mp i.property).1.symm
  rw [← hwt j.val]
  change character (e (d.w₀ (e.symm j.val))) t = _
  rw [← he,e.symm_apply_apply,hw,map_neg,character_neg]

/-- Any matched pair of self-dual dominant weights gives a nonzero top
line in untwisted Tate cohomology whose restriction is nonzero. -/
theorem tate_nonzero : NonzeroAt (G.tateUntwist redG.smooth) j (Untwist.extend ι.pullT) := by
  obtain ⟨r⟩ := d.cascadeParameters_exist redH
  obtain ⟨s⟩ := u.cascadeParameters_exist redG
  let a : fixedRing G.σ.toRingHom := ⟨extremalCoeff redG P u s j.val j.property.2,
    extremalCoeff_fixed_of_Γ redG P u s j.property.1 j.property.2⟩
  let x := Untwist.of K G.T (Symbol.cls _ a)
  have hn : Untwist.extend ι.pullT x ≠ 0 := fun hzero =>
    pull_class_ne ι a r.n (r.manuscript redH).1 (extremal_on_levi redH redG h i j he r s)
      ((Untwist.of K H.T).injective (hzero.trans (map_zero _).symm))
  have hh : u.weights.Highest (G.tateUntwist redG.smooth).rep.onPoints j.val x := by
    constructor
    · apply (u.eig_iff _).mpr
      intro t
      rw [AlgebraAction.act_rep]
      apply (G.tateAction.untwist_weight redG.smooth (G.tate_factors redG.smooth)
        _ (Symbol.cls _ a) _).mpr
      apply tate_class_action
      change G.conjugation.act (P.T.τ t) (extremalCoeff redG P u s _ _) = _ • a.val
      rw [extremalCoeff_conjugation_torus,← ((u.mem_Λ _).mp j.property).1,
        character_add,Units.val_mul,sq]
    intro z hz
    rw [AlgebraAction.act_rep]
    have heq : G.conjugation.act z a.val = (1 : K)^2 • a.val := by
      rw [one_pow,one_smul]
      exact extremalCoeff_conjugation_upper redG P u s j.property.2 hz
    exact ((G.tateAction.untwist_weight redG.smooth (G.tate_factors redG.smooth)
      z (Symbol.cls _ a) 1).mpr (tate_class_action _ _ _ heq)).trans (one_smul K x)
  have hm := (u.weights_and_degrees redG).tate.height.choose.highest_level
    (u.orderSectionData redG) hh (fun hx => hn (by rw [hx,map_zero]))
  exact ⟨⟨x,hm.2.1⟩,hh.1,hn⟩


end
end PhaseTwo.HeightImage
