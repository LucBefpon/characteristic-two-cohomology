import QuotAtlasClosed

/-! Equations and nonvanishing for the image of the open, including
nonreduced test algebras. The vanishing ideal cannot be replaced here
by just the condition that prime spectra map into a closed set. -/
namespace QuotAtlas
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.OrbitOpen
open PhaseTwo.Orbit PhaseTwo.Rep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {y : B →ₐ[K] K} {z : C →ₐ[K] K} {π : B →ₐ[K] C} {U : Set C}

theorem cover_comp_iff (hp : Function.Surjective π) (t : C →ₐ[K] S) :
    Covers (t.comp π) (π ⁻¹' U) ↔ Covers t U := by
  rw [covers_iff,covers_iff]
  change (∀ x, comap t.toRingHom x ∈ comap π.toRingHom ⁻¹' locus (π ⁻¹' U)) ↔ _
  rw [preimage_locus hp]

theorem locally_closed_test (hp : Function.Surjective π) (t : B →ₐ[K] S) :
    (∃! u : Test K U S, u.val.comp π = t) ↔
      RingHom.ker π.toRingHom ≤ RingHom.ker t.toRingHom ∧ Covers t (π ⁻¹' U) := by
  constructor
  · rintro ⟨u,rfl,_⟩
    refine ⟨fun a h => ?_,(cover_comp_iff hp u.val).mpr u.property⟩
    change π a = 0 at h
    change u.val (π a) = 0
    rw [h,map_zero]
  rintro ⟨hk,hc⟩
  let f := AlgHom.liftOfSurjective π hp t hk
  have hf : f.comp π = t := AlgHom.liftOfSurjective_comp π hp t hk
  have h : Covers f U := (cover_comp_iff hp f).mp (hf.symm ▸ hc)
  refine ⟨⟨f,h⟩,hf,fun u hu => Subtype.ext (AlgHom.ext fun a => ?_)⟩
  obtain ⟨b,rfl⟩ := hp a
  exact DFunLike.congr_fun (hu.trans hf.symm) b

theorem image_comp {j : C →ₐ[K] A} {k : B →ₐ[K] A} (hp : Function.Surjective π)
    (hi : Function.Injective j) (e : j.comp π = k)
    (hr : Set.range (comap j.toRingHom) = locus U) :
    RingHom.ker k.toRingHom = RingHom.ker π.toRingHom ∧
    closure (Set.range (comap k.toRingHom)) = Set.range (comap π.toRingHom) ∧
    Set.range (comap k.toRingHom) = comap π.toRingHom '' locus U ∧
    Set.range (comap k.toRingHom) = zeroLocus (RingHom.ker π.toRingHom) ∩ locus (π ⁻¹' U) := by
  have hker : RingHom.ker k.toRingHom = RingHom.ker π.toRingHom := by
    ext a
    change k a = 0 ↔ π a = 0
    rw [←e,AlgHom.comp_apply,map_eq_zero_iff _ hi]
  have him : Set.range (comap k.toRingHom) = comap π.toRingHom '' locus U := by
    rw [←e,←hr,←Set.range_comp]
    rfl
  refine ⟨hker,?_,him,him.trans (locally_closed_image hp)⟩
  rw [closure_range_comap,hker,range_comap_of_surjective _ _ hp]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Output in Spec M_V for the quotient over a closure Z. -/
def InAmbient (red : G.Reductive) (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (z : C →ₐ[K] K) (π : B →ₐ[K] C) (he : X.Equivariant Y π) : Prop :=
  let q := restrictionM he
  let j := firstRoot red Y z
  let k := firstRoot red X y
  let U := charts j
  let I := RingHom.ker q.toRingHom
  X.lieInvariants.map π = Y.lieInvariants ∧
  Function.Surjective q ∧ (firstUntwist X red.smooth).Equivariant (firstUntwist Y red.smooth) q ∧
  j.comp q = k ∧ RingHom.ker k.toRingHom = I ∧
  Topology.IsClosedEmbedding (comap q.toRingHom) ∧
  Set.range (comap q.toRingHom) = zeroLocus I ∧
  closure (Set.range (comap k.toRingHom)) = Set.range (comap q.toRingHom) ∧
  Set.range (comap k.toRingHom) = comap q.toRingHom '' locus U ∧
  Set.range (comap k.toRingHom) = zeroLocus I ∩ locus (q ⁻¹' U) ∧
  ∀ {T : Type} [CommRing T] [Algebra K T] (t : Untwist K X.firstInvariants →ₐ[K] T),
    (∃! u : Test K U T, u.val.comp q = t) ↔ I ≤ RingHom.ker t.toRingHom ∧ Covers t (q ⁻¹' U)

theorem in_ambient [Algebra.FiniteType K C] (red : G.Reductive) (m : Model X y Y z π)
    (hf : Full X y) {F : G.Flag} {D : ℕ} {g : G.Point K}
    (r : Y.OrbitRow (move Y z g) (AlgHom.id K Y.firstInvariants) F D) :
    InAmbient red X y Y z π m.equiv := by
  let := red.domain
  let := source_domain red r
  let := source_finite red r
  have hi := root_injective red.smooth (move_eq Y z g) r
  have hc := root_charts red (move_eq Y z g) r (firstAction Y red.smooth)
    (first_factors Y red.smooth) (first_equivariant Y red.smooth)
  obtain ⟨hl,hq,he,heq,hb,hs,_⟩ := restrictionM_closed red m hf
  obtain ⟨hk,ht,hj,ha⟩ := image_comp hq hi heq (spectrum_image hi hc)
  exact ⟨hl,hq,he,heq,hk,hb,hs,ht,hj,ha,fun t => locally_closed_test hq t⟩

theorem both_ambient {F : G.Flag} (red : G.Reductive) (d : F.Data) (x : Null G) :
    InAmbient red (G.coneAction red.smooth) (coneEval x.val x.property)
      (lieAct red x) (atRep x.property) (quotient x.property)
      (cone_model red.smooth x.property).equiv ∧
    InAmbient red (G.involutionAction red.smooth) (atE red x)
      (groupAction red x) (groupPoint red x) (groupRes red x) (group_model red x).equiv := by
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,hl,_,hg,_⟩ := paired_rows red d x
  have hc := cone_full red x
  exact ⟨in_ambient red (cone_model red.smooth x.property) hc hl,
    in_ambient red (group_model red x) (group_full red x hc) hg⟩

#print axioms locally_closed_test
#print axioms image_comp
#print axioms both_ambient

end
end QuotAtlas
