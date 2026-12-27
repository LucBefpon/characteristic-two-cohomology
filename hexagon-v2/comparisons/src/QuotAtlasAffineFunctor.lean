import QuotAtlasComposition

/-! Comparison with an integral affine source. Evaluation on arbitrary
tests reduces to the local ring of the source at each point. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 710000

variable {K R S A E Q D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing A] [Algebra K A] [IsDomain A] {U : Set R} {V : Set S}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    [Field D] [Algebra K D] [Algebra A D] [IsScalarTower K A D] [IsFractionRing A D]

theorem affine_pull (H : RingedMap (openRings K E U) (Base.rings K A D))
    (a : global (represented K U)) :
    H.app ⊤ (onQuotient E U a) = affineSections K A D (evaluateTest (asTest H) a) := by
  apply sec_ext
  intro x
  obtain ⟨u,_,hu⟩ := H.stalk (open_reps K E U) x.val
  have he : push u (Sections.localTest K E (H.pt x.val)) =
      push (Sections.coord K D x.val) (asTest H) := by
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    exact (hu ⊤ trivial (openCoord K E U r)).trans (Subtype.ext ((gives_read H) x.val r))
  have hn := evaluate_nat u (Sections.localTest K E (H.pt x.val)) a
  rw [he,←evaluate_nat] at hn
  exact congrArg Subtype.val ((hu ⊤ trivial (onQuotient E U a)).symm.trans hn)

theorem asTest_comp (F : RingedMap (openRings K E U) (openRings K Q V))
    (H : RingedMap (openRings K Q V) (Base.rings K A D)) :
    asTest (compose F H) = (toTests F).app (asTest H) := by
  apply Subtype.ext
  apply AlgHom.ext
  intro r
  have h : onQuotient Q V (readCoordinates F r) = F.app ⊤ (openCoord K E U r) :=
    (onQuotient Q V).apply_symm_apply _
  change (affineSections K A D).symm (H.app ⊤ (F.app ⊤ (openCoord K E U r))) = _
  rw [←h,affine_pull,AlgEquiv.symm_apply_apply]
  rfl

def fromGroup (G : AffineGroup K A) (H : RingedMap (openRings K E U) (Base.rings K A D)) :
    Morphism (groupFunctor G) (represented K U) where
  app g := push g.eval (asTest H)
  nat _ _ := rfl

theorem group_generic (G : AffineGroup K A) (H : RingedMap (openRings K E U) (Base.rings K A D)) :
    (fromGroup G H).app G.generic = asTest H := rfl

theorem group_injective (G : AffineGroup K A) :
    Function.Injective (fromGroup (E := E) (D := D) (U := U) G) := by
  intro H J h
  exact asTest_bijective.injective (congrArg (fun m => m.app G.generic) h)

theorem group_comp (G : AffineGroup K A) (F : RingedMap (openRings K E U) (openRings K Q V))
    (H : RingedMap (openRings K Q V) (Base.rings K A D)) :
    fromGroup G (compose F H) = (toTests F).comp (fromGroup G H) := by
  apply Morphism.ext
  intro B _ _ g
  change push g.eval (asTest (compose F H)) = _
  rw [asTest_comp]
  exact (toTests F).nat g.eval (asTest H)

theorem group_surjective (G : AffineGroup K A) :
    Function.Surjective (fromGroup (E := E) (D := D) (U := U) G) := by
  intro m
  obtain ⟨F,h⟩ := asTest_bijective (E := E) (Q := D) |>.surjective (m.app G.generic)
  refine ⟨F,Morphism.ext ?_⟩
  intro B _ _ g
  change push g.eval (asTest F) = _
  rw [h]
  exact m.nat g.eval G.generic

#print axioms affine_pull
#print axioms asTest_comp
#print axioms group_comp
#print axioms group_surjective

end
end QuotAtlas
