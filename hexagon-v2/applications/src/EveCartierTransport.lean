import EveCartierCompare

/-!
# The released bar-to-Tate transport and its normalization

The scalar b in untwisted coordinates becomes b² on the raw cup ring.
The output of the cup generator on the multiplier measures this scalar.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.OrbitOpen
open PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding JointEight
open QuotAtlas TargetBridge FrobBridge FrobBridge.Space
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups} {red : G.Reductive}
    {j : Untwist K G.T →ₐ[K] A} {C : Untwist K G.T →+ Untwist K G.T}
    {v z w : Untwist K G.T}

/-- The ring equivalence used in PhaseTwo.Trace.invariant_tate. -/
abbrev toTate (red : G.Reductive) : G.H ≃+* Untwist K G.T :=
  (G.barExt.trans (PhaseTwo.splitting red)).toRingEquiv.trans (Untwist.of K G.T)

omit [IsAlgClosed K] in
theorem cup_inverse (red : G.Reductive) (x : Untwist K G.T) :
    (toTate red).symm x = (cupMap red x).val := rfl

/-- Equivalence with the cup transport equation in FrobBridge.cup_targets.
The generator T is arbitrary, so in particular one may use invariant_cup. -/
theorem cup_trace (f : Frame p (G.tateUntwist red.smooth) j C v z)
    {T : G.H →+ G.H} (hT : Generator T) (hw : ∃ c : K, c ≠ 0 ∧ w = c • z) :
    let e := toTate red
    let t := (cupMap red w).val
    ∃ b : K, b ≠ 0 ∧ T t = algebraMap K G.H (b^2) ∧
      (∀ y, e (T (t*y)) = b • sectionMap C z (e y)) ∧
      ∀ D : Untwist K G.H →+ Untwist K G.H,
        (∀ x, D (cupMap red x) = cupMap red (sectionMap C z x)) ↔
          ∀ y : Untwist K G.H, T (t*y.val) = (b^2) • (D y).val := by
  intro e t
  obtain ⟨V,hV,he⟩ := change_ring e hT
  obtain ⟨b,hb,h1,h⟩ := normalize (red := red) f hV hw
  have ht : e t = w := e.apply_symm_apply w
  have hm (y : G.H) : e (T (t*y)) = b • sectionMap C z (e y) := by
    rw [← he,map_mul,ht,h]
  refine ⟨b,hb,?_,hm,fun D => ?_⟩
  · apply e.injective
    rw [← he,ht,h1,Untwist.algebraMap_eq]
    exact congrArg (Untwist.of K G.T) ((G.barExt.trans (PhaseTwo.splitting red)).commutes _).symm
  have hx (x : Untwist K G.T) :
      T (t*(cupMap red x).val) = (b^2) • (cupMap red (sectionMap C z x)).val := by
    have h' := hm (e.symm x)
    rw [e.apply_symm_apply] at h'
    calc
      _ = e.symm (b • sectionMap C z x) := (e.symm_apply_eq.mpr h'.symm).symm
      _ = (cupMap red (b • sectionMap C z x)).val := rfl
      _ = _ := by rw [map_smul,Untwist.val_smul]
  constructor
  · intro hD y
    obtain ⟨x,rfl⟩ := (cup_bijective red).2 y
    rw [hD,hx]
  intro hD x
  have a := (hD (cupMap red x)).symm.trans (hx x)
  have e' := congrArg (fun y : G.H => (b^2)⁻¹ • y) a
  rw [inv_smul_smul₀ (pow_ne_zero 2 hb),inv_smul_smul₀ (pow_ne_zero 2 hb)] at e'
  exact (Untwist.of K G.H).symm.injective e'

/-- The particular released cup generator evaluated on the literal product.
The equation holds in the global sections of the given source sheaf. -/
theorem marked_cup (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) (i : d.Λ) (hi : i.val + i.val = d.rootSum)
    (m : SourceAndTargets red d (G.tateUntwist red.smooth) (tateRoot red hn) (sectionMap C z)
      (splittingOnly (G.tateUntwist red.smooth))) :
    let T := (invariant_cup red d).choose
    let t := (cupMap red (product red q i)).val
    let e := toTate red
    let r := openSection K (U := charts (tateRoot red hn)) ⊤
    ∃ b : K, b ≠ 0 ∧ T t = algebraMap K G.H (b^2) ∧
      ∀ y, r (e (T (t*y))) = b • sectionsOf (marked m) ⊤ (r (e y)) := by
  intro T t e r
  obtain ⟨b,hb,h1,h,_⟩ := cup_trace (red := red) f (invariant_cup red d).choose_spec.1
    (product_scalar (red := red) f q i hi)
  refine ⟨b,hb,h1,fun y => ?_⟩
  exact (congrArg r (h y)).trans ((map_smul r b _).trans
    (congrArg (b • ·) (marked_coords m (e y)).symm))

#print axioms cup_inverse
#print axioms cup_trace
#print axioms marked_cup
end EveCartier
end
