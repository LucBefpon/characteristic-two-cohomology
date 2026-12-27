import QuotAtlasAllTests

/-! Recover a continuous point map from a natural transformation.
The local test at each prime determines its image and its units. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S T Q Z : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] {U : Set R} {V : Set S}
    [Field Q] [Algebra K Q] [TopologicalSpace Z] {M : Z → Subalgebra K Q}
    {P L : Target K}

def onFunctions (m : Morphism P L) : global L →ₐ[K] global P where
  toFun s := ⟨fun _ x => atPoint (P := L) s.val (m.app x),by
    intro S T _ _ _ _ u x
    have h := s.property u (m.app x)
    rw [m.nat] at h
    exact h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem unit_locus (rep : Representatives M) (s : Sec M ⊤) :
    IsOpen {x : Z | IsUnit (germ M (U := ⊤) ⟨x,trivial⟩ s)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨v,hv⟩ := (show IsUnit (germ M (U := ⊤) ⟨x,trivial⟩ s) from hx).exists_right_inv
  obtain ⟨W,hw,t,ht⟩ := rep x v
  rw [←ht] at hv
  have he : (restrict (show W ≤ ⊤ from le_top) s * t).val ⟨x,hw⟩ =
      (1 : Sec M W).val ⟨x,hw⟩ := congrArg Subtype.val hv
  obtain ⟨B,hb,i,j,eq⟩ := (germ_eq_iff _ _ hw hw).mp he
  refine ⟨B,fun y hy => ?_,B.isOpen,hb⟩
  exact IsUnit.of_mul_eq_one (germ M ⟨y,i hy⟩ t) (Subtype.ext
    (congrArg (fun a : Sec M B => a.val ⟨y,hy⟩) eq))

variable [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]
    (m : Morphism (represented K V) (represented K U))

def inducedPoint (Q : Type) [Field Q] [Algebra K Q] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] (x : zariski V) : zariski U :=
  letI := Base.localRings K S Q
  let p := m.app (Sections.localTest K Q x)
  let q := IsLocalRing.closedPoint (Base.rings K S Q x.val)
  ⟨comap p.val.toRingHom q,(covers_iff _ _).mp p.property q⟩

theorem induced_unit (x : zariski V) (r : R) :
    IsUnit ((m.app (Sections.localTest K Q x)).val r) ↔ r ∉ (inducedPoint m Q x).val.asIdeal := by
  let := Base.localRings K S Q
  exact IsLocalRing.notMem_maximalIdeal.symm

theorem induced_continuous : Continuous (inducedPoint m Q) := by
  have h : Continuous (fun x => (inducedPoint m Q x).val) := by
    rw [isTopologicalBasis_basic_opens.continuous_iff]
    rintro _ ⟨r,rfl⟩
    let s := onQuotient Q V (onFunctions m (restrictGlobal K U r))
    have he : (fun x => (inducedPoint m Q x).val) ⁻¹' (basicOpen r : Set (PrimeSpectrum R)) =
        {x | IsUnit (germ (openRings K Q V) (U := ⊤) ⟨x,trivial⟩ s)} :=
      Set.ext fun x => (induced_unit (Q := Q) m x r).symm
    rw [he]
    exact unit_locus (open_reps K Q V) s
  exact h.subtype_mk _

theorem local_values (x y : zariski V) (r : R) :
    ((m.app (Sections.localTest K Q x)).val r : Q) =
      ((m.app (Sections.localTest K Q y)).val r : Q) :=
  Sections.same_germ (onFunctions m (restrictGlobal K U r)) x y

theorem tests_ext {m n : Morphism (represented K V) (represented K U)}
    (h : ∀ x : zariski V, ∀ r : R, ((m.app (Sections.localTest K Q x)).val r : Q) =
      ((n.app (Sections.localTest K Q x)).val r : Q)) : m = n := by
  have he (r : R) : onFunctions m (restrictGlobal K U r) = onFunctions n (restrictGlobal K U r) :=
    (Sections.comparison Q V).injective (sec_ext fun x => h x r)
  apply Morphism.ext
  intro T _ _ p
  exact Subtype.ext (AlgHom.ext fun r => congrArg (evaluateTest p) (he r))

#print axioms unit_locus
#print axioms induced_continuous
#print axioms tests_ext

end
end QuotAtlas
