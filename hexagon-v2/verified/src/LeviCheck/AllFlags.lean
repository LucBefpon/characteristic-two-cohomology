import LeviCheck.Sections
import LeviCheck.Strict
import CharTwo.SymbolPairIntrinsic

/-!
# Restriction with independently chosen flags

The compatible chamber is needed to construct the trace. Right translation
of sections carries the resulting chains to any other ambient flag while
commuting with the original left action, including that of the fixed Levi.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AstraSprint.Levi
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {FL : L.Flag} {FG : G.Flag}

/-- Finite good filtration of the restricted space of sections, for
arbitrary choices of both flags and any inducing character. -/
theorem levi_induced_chain (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (dG : FG.Data) (dL : FL.Data) (i : FG.P) :
    Chain (dL.GoodStep (G.leftRegular.alongHom ι)) ⊥ (dG.inducedSpace i) := by
  obtain ⟨J,b,chains⟩ := levi_induced_chains redL redG ι hι dL
  obtain ⟨g,⟨c⟩⟩ := (Isomorphism.identity G).adjust redG J FG
  have sep := G.separating_of_smooth redG.smooth
  let e := c.translatedSections redG b dG redG i
  let r : dG.inducedSpace i →ₗ[K] dG.nabla i :=
    (G.regular.toLinearMap.domRestrict _).codRestrict _ fun x => dG.mem_inducedSpace.mp x.property
  have hr : Function.Surjective r := by
    intro y
    have he := Induced.regular_coordinate sep dG.weights i y
    exact ⟨⟨_,dG.mem_inducedSpace.mpr (he.symm ▸ y.property)⟩,Subtype.ext he⟩
  have he (k : G.Point K) (x : dG.nabla i) :
      e (inducedAct dG.weights i k x) = inducedAct b.weights (c.e i) k (e x) := by
    have t := c.translatedSections_intertwines redG b dG redG i k x
    simp only [Flag.Data.costandard,Induced.onPoints] at t
    exact t.symm
  have hs (k : L.Point K) (x : B) (hx : x ∈ dG.inducedSpace i) :
      (G.leftRegular.alongHom ι).act k x ∈ dG.inducedSpace i := by
    rw [← AlgebraAction.act_rep]
    exact stable_induced ι dG i k x hx
  refine Refine.pull_chain dL (fun k => (G.leftRegular.alongHom ι).act k)
    (G.leftRegular.alongHom ι) bot_le hs
    ((Induced.coordinate sep b.weights (c.e i)).comp (e.toLinearMap.comp r))
    (fun x => ?_) (fun k x => ?_) ?_
  · rw [LinearMap.comp_apply,map_eq_zero_iff _ (Induced.inj sep b.weights _),
      LinearMap.comp_apply,LinearEquiv.coe_coe,map_eq_zero_iff _ e.injective,Submodule.mem_bot]
    exact ⟨fun h => Induced.regular_inj sep (by rw [map_zero]; exact congrArg Subtype.val h),
      fun h => by rw [show x = 0 from Subtype.ext h,map_zero]⟩
  · have ht : r ⟨_,hs k _ x.property⟩ = inducedAct dG.weights i (ι.point k) (r x) := by
      apply Subtype.ext
      change G.regular ((G.leftRegular.alongHom ι).act k x.val) = _
      rw [Refine.along_act,← AlgebraAction.act_rep,G.leftRegular_points]
      exact funext (G.regular_left x.val (ι.point k))
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,ht,he]
    rw [Refine.along_act,← G.leftRegular.act_rep,Induced.translate]
  · rw [Refine.coordinate_range sep b (c.e i) (e.toLinearMap.comp r) (e.surjective.comp hr)]
    exact chains _

/-- The restriction refines the specified filtration of any rational
algebra action and retains every one of its original stages. -/
theorem levi_refine_algebra {C : Type} [CommRing C] [Algebra K C]
    (redL : L.Reductive) (redG : G.Reductive) (ι : L.Hom G) (hι : IsLevi ι)
    (dG : FG.Data) (dL : FL.Data) (X : G.AlgebraAction C) (J : dG.GoodFiltration X) :
    ∃ J' : dL.GoodFiltration (X.alongHom ι),
      J'.Rational (L.separating_of_smooth redL.smooth) ∧ StrictStages ⊤ J'.stage ∧
      ∀ n, ∃ m, J'.stage m = J.stage n := by
  obtain ⟨I,hI⟩ := Refine.refine_filtration (G.separating_of_smooth redG.smooth) ι dG dL X J
    fun i _ => levi_induced_chain redL redG ι hι dG dL i
  obtain ⟨J',hs,hr⟩ := strict_algebra redL I
  refine ⟨J',J'.rational _,hs,fun n => ?_⟩
  obtain ⟨k,hk⟩ := hI n
  obtain ⟨m,hm⟩ := hr k
  exact ⟨m,hm.trans hk⟩

end
end LeviCheck
