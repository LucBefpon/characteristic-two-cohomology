import QuotAtlasRepresent

/-! A morphism of the atlas opens induces a natural transformation on
all affine tests. To show the image lands in the open it suffices to
pass to residue fields. The map itself is defined on the entire algebra. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 770000

variable {K R S T E Q : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] {U : Set R} {V : Set S}
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]

def evaluateTest (p : Test K V T) : global (represented K V) →ₐ[K] T where
  toFun a := atPoint (P := represented K V) a.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem evaluate_nat {D : Type} [CommRing D] [Algebra K D] (l : T →ₐ[K] D)
    (p : Test K V T) (a : global (represented K V)) :
    l (evaluateTest p a) = evaluateTest (push l p) a := a.property l p

theorem covers_from_germs (k : R →ₐ[K] global (represented K V))
    (h : ∀ x : zariski V, ∃ r ∈ U, IsUnit (evaluateTest (Sections.localTest K Q x) (k r)))
    (p : Test K V T) : Covers ((evaluateTest p).comp k) U := by
  apply (covers_iff _ _).mpr
  intro t
  let x : zariski V := ⟨comap p.val.toRingHom t,(covers_iff _ _).mp p.property t⟩
  obtain ⟨L,_,_,l,hl⟩ := residue_test K t
  have hv (s : S) : IsUnit ((l.comp p.val) s) ↔ s ∉ x.val.asIdeal :=
    isUnit_iff_ne_zero.trans (not_congr (hl (p.val s)))
  obtain ⟨u,⟨_,hu⟩,_⟩ := coord_lift (E := Q) x.val (l.comp p.val) hv
  have he : push u (Sections.localTest K Q x) = push l p := Subtype.ext (AlgHom.ext hu)
  obtain ⟨r,hr,ha⟩ := h x
  have hn := (ha.map u).ne_zero
  rw [evaluate_nat,he,←evaluate_nat] at hn
  exact (mem_zariski _).mpr ⟨r,hr,mt (hl _).mpr hn⟩

variable (F : RingedMap (openRings K E U) (openRings K Q V))

def readCoordinates : R →ₐ[K] global (represented K V) :=
  (onQuotient Q V).symm.toAlgHom.comp ((F.app ⊤).comp (openCoord K E U))

theorem readCoordinates_local (x : zariski V) (r : R) :
    evaluateTest (Sections.localTest K Q x) (readCoordinates F r) =
      germ (openRings K Q V) (U := preimage F.cont ⊤) ⟨x,trivial⟩ (F.app ⊤ (openCoord K E U r)) := by
  apply Subtype.ext
  exact congrArg (fun s : Sec (openRings K Q V) ⊤ => s.val ⟨x,trivial⟩)
    ((onQuotient Q V).apply_symm_apply (F.app ⊤ (openCoord K E U r)))

theorem readCoordinates_covers (p : Test K V T) :
    Covers ((evaluateTest p).comp (readCoordinates F)) U := by
  apply covers_from_germs (Q := Q) _ _ p
  intro x
  obtain ⟨r,hr,hn⟩ := (mem_zariski _).mp (F.pt x).property
  have h : IsUnit (germ (openRings K E U) (U := ⊤) ⟨F.pt x,trivial⟩ (openCoord K E U r)) :=
    Sections.coord_unit hn
  obtain ⟨u,_,hu⟩ := F.stalk (open_reps K E U) x
  refine ⟨r,hr,?_⟩
  rw [readCoordinates_local,←hu ⊤ trivial (openCoord K E U r)]
  exact h.map u

def toTests : Morphism (represented K V) (represented K U) where
  app p := ⟨_,readCoordinates_covers F p⟩
  nat l p := Subtype.ext (AlgHom.ext fun r => evaluate_nat l p (readCoordinates F r))

theorem toTests_local (x : zariski V) (r : R) :
    ((toTests F).app (Sections.localTest K Q x)).val r =
      germ (openRings K Q V) (U := preimage F.cont ⊤) ⟨x,trivial⟩ (F.app ⊤ (openCoord K E U r)) :=
  readCoordinates_local F x r

#print axioms covers_from_germs
#print axioms toTests
#print axioms toTests_local

end
end QuotAtlas
