import AstraSprint.GeometricLevi

noncomputable section
namespace CharTwo.AstraSprint

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.ConstantRees CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.SplittingUpgrades
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector CharTwo.Extension.Integration
open CharTwo.Lattice
variable [IsAlgClosed K]

/-! Equivariant maps on *self-Ext*, evaluated on the reduced restricted cone.
The map on geometric points need not come from a morphism of the reduced cones.
All uses of taking a square root below take place in the residue field. -/

abbrev Nil (G : AffineGroup K B) := {v : G.lie // G.rsq v = 0}

omit [IsAlgClosed K] [Algebra.FiniteType K B] in
theorem square_smul {v : G.lie} (hv : G.rsq v = 0) (t : K) :
    G.rsq (t • v) = 0 := by
  apply Subtype.ext
  change (t • v.val) * (t • v.val) = 0
  have hv' : v.val * v.val = 0 := congrArg Subtype.val hv
  rw [smul_mul_smul_comm, hv', smul_zero]

def evaluate (red : G.Reductive) (x : Nil G) : G.FirstExt →ₐ[K] K :=
  (coneEval x.1 x.2).comp ((G.coneAction red.smooth).firstInvariants.val.comp
    red.extEvaluation.toAlgHom)

omit [IsAlgClosed K] in
theorem evaluate_val (red : G.Reductive) (x : Nil G) (a : G.FirstExt) :
    evaluate red x a = coneEval x.1 x.2 (red.extEvaluation a).val := rfl

def pointOf (red : G.Reductive) (p : G.FirstExt →ₐ[K] K) : Nil G :=
  lieOfConePoint (extendFromConeFirst (G.coneAction red.smooth)
    (p.comp red.extEvaluation.symm.toAlgHom))

theorem evaluate_pointOf (red : G.Reductive) (p : G.FirstExt →ₐ[K] K) :
    evaluate red (pointOf red p) = p := by
  apply AlgHom.ext
  intro a
  rw [evaluate_val, pointOf, coneEval_lieOfConePoint, extendFromConeFirst_apply]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]

omit [IsAlgClosed K] in
theorem evaluate_injective (red : G.Reductive) : Function.Injective (evaluate red) := by
  intro x y h
  have he : coneEval x.1 x.2 = coneEval y.1 y.2 := by
    apply AlgHom.ext
    intro c
    apply frobenius_inj K 2
    simp only [frobenius_def, ← map_pow]
    have hc : c ^ 2 ∈ (G.coneAction red.smooth).firstInvariants :=
      (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨c, rfl⟩)
    obtain ⟨a,ha⟩ := red.extEvaluation.surjective ⟨c ^ 2, hc⟩
    rw [← show (red.extEvaluation a).val = c ^ 2 from congrArg Subtype.val ha]
    exact DFunLike.congr_fun h a
  have hv := congrArg (fun p : G.Cone →ₐ[K] K => (G.conePoints (R := K) p).val) he
  have hx : (G.conePoints (R := K) (coneEval x.1 x.2)).val = x.1.val.lin :=
    coneEval_vector x.1 x.2
  have hy : (G.conePoints (R := K) (coneEval y.1 y.2)).val = y.1.val.lin :=
    coneEval_vector y.1 y.2
  exact Subtype.ext (Subtype.ext (Dual.ext (LinearMap.congr_fun (hx.symm.trans (hv.trans hy)))))

omit [IsAlgClosed K] in
theorem evaluate_translate (red : G.Reductive) (x : Nil G) (g : G.Point K)
    {y : Nil G} (hy : localAd g x.1 = y.1) (a : G.FirstExt) :
    evaluate red y a = evaluate red x (G.extAction.act g⁻¹ a) := by
  rw [evaluate_val, evaluate_val, coneEval_translate red.smooth x.1 x.2 g y.2 hy,
    AlgHom.comp_apply]
  obtain ⟨X,hX,hiso⟩ := ((Direct.comparison red).comparison (Direct.maps red)).cup
  exact congrArg (coneEval x.1 x.2)
    ((AlgebraAction.Equivariant.on_act hX g⁻¹ (red.extEvaluation a)).trans
      (congrArg Subtype.val (AlgebraAction.Equivariant.on_act hiso.forward g⁻¹ a)))

omit [IsAlgClosed K] in
theorem evaluate_pull (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (x : Nil L) (y : Nil G) (hy : ι.tangent x.1 = y.1) (a : G.FirstExt) :
    evaluate redL x (ι.pullExt a) = evaluate redG y a := by
  rw [evaluate_val, evaluate_val, redL.extEvaluation_natural redG ι a]
  change coneEval x.1 x.2 (ι.pullN (redG.extEvaluation a).val) = _
  obtain ⟨p,hp⟩ := G.polyD.restrict_surjective (redG.extEvaluation a).val
  rw [← hp, Hom.pullN_restrict, coneEval_poly, coneEval_poly, ← hy]
  exact L.model.law.pull_eval G.model.law ι.tangent x.1 p

variable {ι : L.Hom G} {f : G.FirstExt →ₐ[K] L.FirstExt}

omit [IsAlgClosed K] in
theorem map_act (hf : L.extAction.Over G.extAction ι f) (g : L.Point K) (a : G.FirstExt) :
    L.extAction.act g (f a) = f (G.extAction.act (ι.point g) a) := by
  have he : ι.dual (L.pointDual g) = G.pointDual (ι.point g) :=
    Dual.ext fun b => (Hom.point_eval ι g b).symm
  rw [← AlgebraAction.act_rep, ← AlgebraAction.act_rep]
  have h := AlgebraAction.over_action.mp hf (L.pointDual g) a
  rwa [he] at h

omit [IsAlgClosed K] in
theorem scaled_value (red : G.Reductive) (x : Nil G) (t : K) {y : Nil G}
    (hy : y.1 = t • x.1) {q : ℕ} {a : G.FirstExt} (ha : a ∈ G.FirstExtq q) :
    evaluate red y a = t ^ q * evaluate red x a := by
  obtain ⟨p, hp, he⟩ := (red.extEvaluation_degree q a).mpr ha
  change p.IsHomogeneous q at hp
  change G.polyD.restrict p = (red.extEvaluation a).val at he
  rw [evaluate_val, evaluate_val, ← he, coneEval_poly, coneEval_poly, hy]
  unfold Restricted.atVector
  rw [map_smul]
  exact hp.aeval_smul t _

theorem point_fixed (redL : L.Reductive) (redG : G.Reductive)
    (hf : L.extAction.Over G.extAction ι f) (x : Nil L) (g : L.Point K)
    (hg : localAd g x.1 = x.1) :
    let v := pointOf redG ((evaluate redL x).comp f)
    localAd (ι.point g) v.1 = v.1 := by
  intro v
  have hh : G.rsq (localAd (ι.point g) v.1) = 0 := by rw [localAd_sq, v.2, map_zero]
  suffices h : (⟨localAd (ι.point g) v.1, hh⟩ : Nil G) = v from congrArg Subtype.val h
  apply evaluate_injective redG
  apply AlgHom.ext
  intro a
  rw [evaluate_translate redG v (ι.point g) rfl, ← map_inv]
  dsimp only [v]
  rw [evaluate_pointOf, AlgHom.comp_apply, AlgHom.comp_apply, ← map_act hf]
  exact (evaluate_translate redL x g (y := x) hg (f a)).symm

theorem TorusCentralizer.lift_point (h : TorusCentralizer ι)
    (hi : Function.Surjective ι.pull) (redL : L.Reductive) (redG : G.Reductive)
    (hf : L.extAction.Over G.extAction ι f) (x : Nil L) :
    ∃ w : Nil L, (∀ g : L.Point K, localAd g x.1 = x.1 → localAd g w.1 = w.1) ∧
      ∀ a : G.FirstExt, evaluate redL x (f a) = evaluate redL w (ι.pullExt a) := by
  obtain ⟨S,hcent,hfix⟩ := h.fixed_space hi redG
  let v := pointOf redG ((evaluate redL x).comp f)
  have hv (g : L.Point K) (hg : localAd g x.1 = x.1) :
      localAd (ι.point g) v.1 = v.1 := point_fixed redL redG hf x g hg
  obtain ⟨w,hw⟩ := hfix v.1 fun s hs => hv s (by
    apply centralizer_ad (S := {s}) _ (Set.mem_singleton s)
    intro a ha
    have ha0 : a = 0 := L.separating_of_smooth redL.smooth fun g => by
      have hg : g ∈ Subgroup.centralizer ({s} : Set (L.Point K)) :=
        Subgroup.mem_centralizer_iff.mpr (by rintro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hcent s hs g)
      rw [ha g hg, map_zero]
    rw [ha0,map_zero])
  have hw0 : L.rsq w = 0 := ι.inj_tangent hi (by
    rw [map_zero]
    exact (ι.tangent_sq w).trans (by change G.rsq (ι.tangent w) = 0; rw [hw, v.2]))
  refine ⟨⟨w,hw0⟩, ?_, ?_⟩
  · intro g hg
    apply ι.inj_tangent hi
    change ι.tangent (localAd g w) = ι.tangent w
    rw [← ι.tangent_localAd redL.smooth, hw, hv g hg]
  intro a
  rw [evaluate_pull redL redG ι _ v hw]
  exact DFunLike.congr_fun (evaluate_pointOf redG ((evaluate redL x).comp f)).symm a

end CharTwo.AstraSprint
end

