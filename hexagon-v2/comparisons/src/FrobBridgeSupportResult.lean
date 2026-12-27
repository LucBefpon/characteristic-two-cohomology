import FrobBridgeOperators
import FrobBridgeSimultaneous
import FrobBridgeLiftCriterion

/-! All the target, ideal and reduced-subspace squares for one extension.
There is no hypothesis of stability on either side of the immersion. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
open CharTwo CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

theorem Space.Along.retract {X Y : Space} {f : X ⟶ Y} {σ : X.FromFrob} {ψ : Y.FromFrob}
    (h : Along f σ ψ) (hl : LocalLift f) (hn : unit Y.absolute ≫ ψ = 𝟙 Y.structureModule) :
    unit X.absolute ≫ σ = 𝟙 X.structureModule := by
  apply (retract_iff_one _).mpr
  intro U
  apply Modules.local_ext X.structureModule (U := U)
  intro x
  obtain ⟨V,hv,i,_⟩ := hl U 1 x
  refine ⟨preimage f.cont V,hv,i,?_⟩
  have ht := (along_iff _ _ _).mp h V 1
  rw [(retract_iff_one _).mp hn,map_one] at ht
  change X.res i (sectionsOf σ U 1) = X.res i 1
  rw [section_natural,map_one]
  exact ht.symm

variable {K A R E Q Y ι : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field Q] [Algebra K Q] [Algebra R Q]
    [IsScalarTower K R Q] [IsFractionRing R Q] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] {O : Opens Y} {U : Set R}
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data} {X : G.AlgebraAction R}
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [∀ y, IsLocalRing (P.stalks y)] {a : P.Cover T} {F : RingedMap P.stalks (openRings K Q U)}
    {o : P.Patch R O} {α : Action X P.stalks} {C : R →+ R} {D : E →+ E}
    {τ : Operator (Base.rings K R E) 1} {ψ : P.FMap} {σ : Operator (openRings K Q U) 1}

theorem AtTarget.support (h : AtTarget a F σ o d α C D τ ψ)
    (ho : Topology.IsOpenEmbedding F.pt) (hi : StalkIso F)
    {Z : Set Y} (hz : IsClosed Z)
    (ht : α.Invariant ⊤ Z ∨ (PrimeDivisor Z ∧ α.Invariant B.plus Z)) :
    letI := Base.localRings K R Q
    let r := representatives a.charts a.cover
    let s := open_reps K Q U
    let hw := hz.preimage F.cont
    let i := Closed.restriction r s hz hw F (fun _ hx => hx)
    let A := Closed.space r hz
    let M := Closed.space s hw
    ∃ (k : ψ.Stable Z) (l : Preserves σ (F.pt ⁻¹' Z)),
      let v := onClosed a hz k
      let u := Closed.induced s hw l
      let k' := (supplied_stable a ψ Z).mpr k
      let l' := (atlas_stable s σ _).mpr l
      IdealRetraction k' ∧ IdealRetraction l' ∧
      IdealAlong (immersion a F) (fun _ hx => hx) l' k' ∧
      unit A.absolute ≫ v = 𝟙 A.structureModule ∧
      unit M.absolute ≫ u = 𝟙 M.structureModule ∧
      Along (closedIn a hz) v (givenEquiv a ψ) ∧
      (∀ v' : A.FromFrob, Along (closedIn a hz) v' (givenEquiv a ψ) → v' = v) ∧
      Along (Closed.embed s hw) u (sourceEquiv σ) ∧ Along i u v ∧
      i ≫ closedIn a hz = Closed.embed s hw ≫ immersion a F ∧
      ∀ (W : Set Y) (hw' : IsClosed W) (j : W ⊆ Z) (m : ψ.Stable W),
        Along (Closed.subspace r hz hw' j) (onClosed a hw' m) v := by
  let := Base.localRings K R Q
  intro r s hw i A M
  have k := ht.elim (h.result.group Z hz) (fun h' => h.result.borel Z h'.1 h'.2)
  have hn := h.canonical.retract
  have hn' := h.along.retract (immersion_lifts a F ho hi) hn
  obtain ⟨hr,hnv,hv,huv⟩ := onClosed_spec a hz k hn
  obtain ⟨l,ha,hu⟩ := immersion_cut a hz k F ho hi h.along
  refine ⟨k,l,hr,⟨rfl,ideal_retract hn' _⟩,ha,hnv,
    Closed.induced_retract s hw l ((retract_iff_one _).mp hn'),hv,huv,
    Closed.induced_along s hw l,hu,?_,fun _ hw' j m => onClosed_nested a hz k hw' j m⟩
  exact congrArg (fun f => f ≫ (presentation a).hom)
    (Closed.restriction_square r s hz hw F (fun _ hx => hx))

open CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding (Extension)

variable [IsDomain R]

/-- For a fixed scalar structure on the field E the affine operator may
be fixed before considering targets. Only its restriction to the image
was required of the auxiliary τ. The supplied map ψ is unchanged. -/
theorem AtTarget.uniform (h : AtTarget a F σ o d α C D τ ψ)
    (he : Extension C D) (b : Base.Splits d X C) :
    D = (b E).choose ∧ AtTarget a F σ o d α C (b E).choose (onSpec b E) ψ := by
  let := Base.localRings K R E
  have he' : Extension C (b E).choose := (b E).choose_spec.1
  have eq : D = (b E).choose := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨v,r,hr,hz⟩ := Jacobson.clear_square R z
    apply mul_left_cancel₀ (show algebraMap R E r ≠ 0 from mt IsFractionRing.to_map_eq_zero_iff.mp hr)
    rw [he.clear hz,he'.clear hz]
  have hb : Compatible d C (b E).choose (onSpec b E) Base.self (Base.action X E) (onSpec b E) :=
    (b E).choose_spec.2.2.choose_spec
  have hv (U : Opens Y) (s : Sec P.stalks U) (x : U) :
      ((a.realize ψ).app U s).val x = (b E).choose (s.val x) := by
    obtain ⟨t,rfl⟩ := (a.equiv U).surjective s
    rw [a.realize_apply,a.equiv_apply,a.equiv_apply,←eq]
    exact h.result.values U _ t
  have same := o.identification.intertwines hv hb.values
  refine ⟨eq,⟨?_,h.along,h.unique,h.canonical,h.group,h.borel⟩⟩
  refine ⟨h.result.canonical,h.result.retract,?_,h.result.base,h.result.unique,?_,
    h.result.group,h.result.borel,h.result.quotient⟩
  · rw [←eq]
    exact h.result.values
  intro U i t
  apply (a.equiv U).injective
  rw [←a.realize_apply,AlgEquiv.apply_symm_apply,same,AlgEquiv.apply_symm_apply]

/-- On the given cover the actual chart maps are forced. In particular
the assembly predicate concerns the very ψ in the immersion square. -/
theorem AtTarget.charts (h : AtTarget a F σ o d α C D τ ψ) (he : Extension C D) :
    ∃! m : ∀ i, T i →+ T i, (∀ i, FLinear 1 (m i) ∧ m i 1 = 1) ∧
      (∀ i t, (m i t : E) = D t) ∧ GivenSheaf.Assembles a ψ m := by
  let e (i : ι) : T i ≃ₐ[K] P.obj (a.dom i) :=
    AlgEquiv.ofBijective (a.patch i).coord (a.coord_bijective i)
  let m (i : ι) : T i →+ T i :=
    (e i).symm.toAlgHom.toAddMonoidHom.comp
      ((ψ.app (a.dom i)).comp (e i).toAlgHom.toAddMonoidHom)
  have hc (i : ι) (t : T i) :
      ψ.app (a.dom i) ((a.patch i).coord t) = (a.patch i).coord (m i t) :=
    ((e i).apply_symm_apply _).symm
  have hm (i : ι) (t : T i) : (m i t : E) = D t := by
    have eq := h.result.values _ (a.inhabited i) ((a.patch i).coord t)
    rw [hc,(a.patch i).value,(a.patch i).value] at eq
    exact eq
  refine ⟨m,⟨?_,hm,h.result.assemble he he m hm⟩,?_⟩
  · intro i
    constructor
    · intro x y
      apply (a.coord_bijective i).1
      rw [←hc,map_mul,map_pow,ψ.linear,map_mul,←hc]
    · apply (a.coord_bijective i).1
      rw [←hc,map_one]
      exact (retract_iff_one _).mp h.canonical.retract _
  intro n hn
  exact funext fun i => AddMonoidHom.ext fun t =>
    Subtype.ext ((hn.2.1 i t).trans (hm i t).symm)

/-- On the nonempty common patch the auxiliary affine witness is in
fact forced on all of Spec R, by density and uniqueness on coordinates. -/
theorem AtTarget.affine_eq (h : AtTarget a F σ o d α C D τ ψ)
    (he : Extension C D) (b : Base.Splits d X C) (ho : (O : Set Y).Nonempty) :
    τ = onSpec b E := by
  have ht := (h.uniform he b).2
  let W : Opens (PrimeSpectrum R) := o.identification.image le_rfl
  obtain ⟨x,hx⟩ := ho
  let y : W := o.identification.param le_rfl ⟨x,hx⟩
  have hw : (W : Set (PrimeSpectrum R)).Nonempty := ⟨y.val,y.property⟩
  have eq (s : Sec (Base.rings K R E) W) : τ.app W s = (onSpec b E).app W s := by
    apply (o.identification.pull (le_rfl : O ≤ O)).injective
    apply (a.equiv O).symm.injective
    exact (h.result.extendsOn O le_rfl s).symm.trans (ht.result.extendsOn O le_rfl s)
  let z : Identification (Base.rings K R E) (Base.rings K R E) ⊤ := Base.self
  apply z.orbitOpen.unique ⟨⊥,trivial⟩
  intro r
  let u := baseOn z.orbitOpen.regular le_rfl r
  have huv := eq (restrict (show W ≤ ⊤ from le_top) u)
  rw [←τ.natural,←(onSpec b E).natural] at huv
  apply dense_ext hw
  intro t ht
  exact congrArg (fun v : Sec (Base.rings K R E) W => v.val ⟨t.val,ht⟩) huv

#print axioms AtTarget.affine_eq
#print axioms AtTarget.uniform
#print axioms AtTarget.charts

#print axioms Space.Along.retract
#print axioms AtTarget.support

end
end FrobBridge
