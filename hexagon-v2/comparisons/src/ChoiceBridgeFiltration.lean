import ChoiceBridgeUntwist

/-!
Transport the same untwisted Levi restriction and every filtration stage.
The comap formula holds on arbitrary test algebras. In the kernel the
induced-module quotient uses the given label and the given map composed
with the stage equivalence.
-/

noncomputable section
namespace CharTwo.RatCoh.First.ChoiceBridge
open AffineGroup Symbol Frontier.Tate
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
  {G : AffineGroup K A} {L : AffineGroup K B} {F : L.Flag} {d : F.Data}

theorem strict_pull (e : C ≃ₐ[K] D) {V : Submodule K D} {f : ℕ → Submodule K D}
    (hf : StrictStages V f) :
    StrictStages (V.comap e.toLinearMap) (fun n => (f n).comap e.toLinearMap) := by
  intro n
  obtain ⟨h, hs⟩ := hf n
  let u := RationalIso.stageEquiv e (f n)
  refine ⟨Module.Finite.of_injective u.toLinearMap u.injective, ?_⟩
  rcases hs with he | hlt
  · exact Or.inl (congrArg (fun W : Submodule K D => W.comap e.toLinearMap) he)
  refine Or.inr ⟨Submodule.comap_mono hlt.le, fun hle => hlt.not_ge ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact hle (show x ∈ (f (n+1)).comap e.toLinearMap from hy)

/-- Equality of base-changed stages inside the ambient representations. -/
theorem stage_over (e : C ≃ₐ[K] D) (V : Submodule K D)
    (R : Type) [CommRing R] [Algebra K R] :
    ((V.comap e.toLinearMap).subtype.baseChange R).range =
      (V.subtype.baseChange R).range.comap (e.toLinearMap.baseChange R) := by
  let W := V.comap e.toLinearMap
  let u := RationalIso.stageEquiv e V
  have h : e.toLinearMap.comp W.subtype = V.subtype.comp u.toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hb (x : R ⊗[K] ↥W) :
      e.toLinearMap.baseChange R (W.subtype.baseChange R x) =
        V.subtype.baseChange R (u.toLinearMap.baseChange R x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h, LinearMap.baseChange_comp,
      LinearMap.comp_apply]
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hb y).symm⟩
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := LinearMap.baseChange_surjective R (g := u.toLinearMap) u.surjective y
  exact ⟨z, Representation.injective_test R (f := e.toLinearMap) e.injective ((hb z).trans hy)⟩

section
variable [IsAlgClosed K] {X : L.AlgebraAction C} {Y : L.AlgebraAction D}
  {e : C ≃ₐ[K] D} (h : RationalIso X Y e)
  {W : Submodule K C} {V : Submodule K D} (he : V.comap e.toLinearMap = W)
  (I : GoodFiltrationSub d Y.rep V)

omit [IsAlgClosed K] in
private theorem on_points (h : RationalIso X Y e) (g : L.Point K) (x : C) :
    Y.rep.onPoints g (e x) = e (X.rep.onPoints g x) := by
  rw [AlgebraAction.act_rep, AlgebraAction.act_rep, h.act]

/-- Pull back the submodule factors without reindexing the filtration. -/
def subStages : GoodFiltrationSub d X.rep W where
  stage n := (I.stage n).comap e.toLinearMap
  zero := by rw [I.zero, Submodule.comap_bot, LinearMap.ker_eq_bot]; exact e.injective
  mono _ _ hm := Submodule.comap_mono (I.mono hm)
  le n := he ▸ Submodule.comap_mono (f := e.toLinearMap) (I.le n)
  exhaustive x hx := I.exhaustive (e x) (show x ∈ V.comap e.toLinearMap by rw [he]; exact hx)
  stable n g x hx := by
    change e (X.rep.onPoints g x) ∈ I.stage n
    rw [← on_points h]
    exact I.stable n g _ hx
  factor n := by
    rcases I.factor n with hn | ⟨a, ha, p, hp, hk, hi⟩
    · exact Or.inl (congrArg (fun U : Submodule K D => U.comap e.toLinearMap) hn)
    let u := RationalIso.stageEquiv e (I.stage (n+1))
    refine Or.inr ⟨a, ha, p.comp u.toLinearMap, hp.comp u.surjective, fun x => hk (u x), ?_⟩
    intro g x
    refine Eq.trans (congrArg p ?_) (hi g (u x))
    exact Subtype.ext (on_points h g x.val).symm

theorem subStages_test (sep : L.separating) (n : ℕ) :
    (SubStages.rep (subStages h he I) sep n).TestMap (SubStages.rep I sep n)
      (RationalIso.stageEquiv e (I.stage n)).toLinearMap := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  rw [SubStages.points, SubStages.points]
  exact Subtype.ext (on_points h g x.val)

end

private theorem along_iso {X : G.AlgebraAction C} {Y : G.AlgebraAction D} {e : C ≃ₐ[K] D}
    (h : RationalIso X Y e) (ι : L.Hom G) :
    RationalIso (X.alongHom ι) (Y.alongHom ι) e := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  rw [AlgebraAction.alongHom_action, AlgebraAction.alongHom_action]
  exact AlgebraAction.Equivariant.on_rep h.forward (ι.dual u) x

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsAlgClosed K]
attribute [local instance] finite_first finite_dist

omit [Algebra.FiniteType K B] in
theorem restricted_iso (s : G.Smooth) (ι : L.Hom G) :
    RationalIso ((untwistedAction s).alongHom ι) ((G.extUntwist s).alongHom ι)
      (Untwist.equiv (algebraComparison G)) :=
  along_iso (untwisted s) ι

/-- The stages of the actual kernel, for any chosen filtration in the
self-extension model. The comparison works over every test algebra. -/
theorem kernel_stages (s : G.Smooth) (ι : L.Hom G) (d : F.Data)
    (I : GoodFiltrationSub d ((G.extUntwist s).alongHom ι).rep
      (LinearMap.ker (Untwist.extend ι.pullExt).toLinearMap)) (sep : L.separating) (n : ℕ) :
    let J := subStages (restricted_iso s ι) (untwisted_kernel ι) I
    (SubStages.rep J sep n).TestMap (SubStages.rep I sep n)
      (RationalIso.stageEquiv (Untwist.equiv (algebraComparison G)) (I.stage n)).toLinearMap ∧
    ∀ (R : Type) [CommRing R] [Algebra K R], SubStages.over J R n =
      (SubStages.over I R n).comap ((Untwist.equiv (algebraComparison G)).toLinearMap.baseChange R) :=
  ⟨subStages_test _ _ I sep n, fun R _ _ => stage_over _ (I.stage n) R⟩

/-- The literal rational restriction conclusion of B for the derived
sum. Its kernel and the restriction itself use the original pull map. -/
theorem levi_filtration (h : G.Reductive) (k : L.Reductive) (ι : L.Hom G)
    (hι : CharTwo.AstraSprint.Levi.IsLevi ι) (d : F.Data) :
    RationalRestriction d (L.separating_of_smooth k.smooth)
      ((untwistedAction h.smooth).alongHom ι) (untwistedAction k.smooth)
      (Untwist.extend (restriction ι)) := by
  have a := (theoremB_levi_rational k h ι hι d).1
  obtain ⟨J, -, hj⟩ := a.source
  obtain ⟨I, -, hi, -⟩ := a.kernel
  let sep := L.separating_of_smooth k.smooth
  let u := restricted_iso h.smooth ι
  let P := u.good d J
  let Q := subStages u (untwisted_kernel ι) I
  have onto : Function.Surjective (Untwist.extend (restriction ι)) := by
    intro y
    obtain ⟨x, hx⟩ := a.onto (Untwist.equiv (algebraComparison L) y)
    refine ⟨(Untwist.equiv (algebraComparison G)).symm x,
      (Untwist.equiv (algebraComparison L)).injective ?_⟩
    rw [untwisted_pull, AlgEquiv.apply_symm_apply, hx]
  refine ⟨⟨P, P.rational sep, ?_⟩, ?_, onto, ⟨Q, rational_sub Q sep, ?_, fun R _ _ =>
    SubStages.over_kernel R (f := (Untwist.extend (restriction ι)).toLinearMap) onto Q⟩⟩
  · have hP := strict_pull (Untwist.equiv (algebraComparison G)) hj
    rw [Submodule.comap_top] at hP
    exact hP
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (untwisted_restriction h.smooth k.smooth ι) u x
  have hQ := strict_pull (Untwist.equiv (algebraComparison G)) hi
  rw [untwisted_kernel] at hQ
  exact hQ

#print axioms strict_pull
#print axioms stage_over
#print axioms subStages
#print axioms subStages_test
#print axioms restricted_iso
#print axioms kernel_stages
#print axioms levi_filtration

end CharTwo.RatCoh.First.ChoiceBridge
end
