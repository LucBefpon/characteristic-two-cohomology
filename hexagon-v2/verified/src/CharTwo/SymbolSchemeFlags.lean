import CharTwo.SymbolSchemeOpposite

/-!
# Correspondence for entire input pairs

The chart and reduced Borel point conventions agree with arbitrary
closed embeddings of split tori and Borel subgroup schemes. We also
record the scheme-theoretic opposite for the original embeddings.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {f : G.SplitMap r} {U V : G.SubgroupEquations}

namespace SplitMap

theorem ClosedImmersion.ideal (hf : f.ClosedImmersion) :
    hf.equations.ideal = RingHom.ker f.pull.toRingHom := by
  refine le_antisymm ((hf.equations.test _ _).mp
    (show f.hom _ (universal K r) ∈ hf.equations.points _ from ⟨_,rfl⟩)) ?_
  intro a ha
  obtain ⟨t,ht⟩ := hf.equations.universal
  have e := congrArg (fun y : G.Point hf.equations.Coord => y.eval a) ht
  change (f.hom _ t).eval a = Ideal.Quotient.mk _ a at e
  rw [f.hom_eval,show f.pull a = 0 from ha,map_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm

theorem ker_eq_hull [Infinite K] (f : G.SplitMap r) :
    RingHom.ker f.pull.toRingHom = Hull.ideal (f.hom K).range := by
  apply Ideal.ext
  intro a
  change f.pull a = 0 ↔ ∀ x ∈ (f.hom K).range, x.eval a = 0
  constructor
  · rintro h _ ⟨t,rfl⟩
    rw [f.hom_eval,h,map_zero]
  intro h
  exact laurent_ext fun t => by rw [←f.hom_eval,h _ ⟨t,rfl⟩,map_zero]

def chartEquiv [Infinite K] (G : AffineGroup K A) (r : ℕ) :
    {f : G.SplitMap r // f.ClosedImmersion} ≃ G.Torus r where
  toFun f := f.property.torus
  invFun T := ⟨T.splitMap,T.splitMap_closed⟩
  left_inv f := Subtype.ext f.property.recover
  right_inv T := T.recover_chart

def maximalEquiv [Infinite K] (G : AffineGroup K A) (r : ℕ) :
    {f : G.SplitMap r // f.ClosedImmersion ∧ f.Maximal} ≃ {T : G.Torus r // T.Maximal} where
  toFun f := ⟨f.property.1.torus,f.property.1.maximal_iff.mp f.property.2⟩
  invFun T := ⟨T.val.splitMap,T.val.splitMap_closed,T.val.splitMap_maximal.mpr T.property⟩
  left_inv f := Subtype.ext f.property.1.recover
  right_inv T := Subtype.ext T.val.recover_chart

end SplitMap

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem SubgroupEquations.ideal_eq_hull (U : G.SubgroupEquations) [IsReduced U.Coord] :
    U.ideal = Hull.ideal (U.points K) := by
  let := U.immersion.finite_type
  have e := U.incl.ker_eq_vanish U.scheme.separating_of_reduced
  rwa [U.range,U.kernel] at e

def borelEquiv (G : AffineGroup K A) :
    {U : G.SubgroupEquations // U.SchemeBorel} ≃ {H : Subgroup (G.Point K) // G.Borel H} where
  toFun U := ⟨U.val.points K,(U.val.schemeBorel_iff_ground.mp U.property).2⟩
  invFun H := ⟨H.property.scheme.closed.equations,
    H.property.scheme.closed.schemeBorel_equations.mpr H.property.scheme⟩
  left_inv U := by
    let h := (U.val.schemeBorel_iff_ground.mp U.property).2
    let := (U.val.schemeBorel_iff_ground.mp U.property).1
    have hc := h.scheme.closed
    let := (hc.equations.schemeBorel_iff_ground.mp
      (hc.schemeBorel_equations.mpr h.scheme)).1
    exact Subtype.ext (SubgroupEquations.eq_iff_ground.mpr (Hull.rational _ h.1.1))
  right_inv H := Subtype.ext (Hull.rational _ H.property.1.1)

namespace SplitMap

def InSubgroup (f : G.SplitMap r) (U : G.SubgroupEquations) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ U.points S

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem ClosedImmersion.le_ideal_iff (hf : f.ClosedImmersion) (U : G.SubgroupEquations) :
    f.InSubgroup U ↔ U.ideal ≤ RingHom.ker f.pull.toRingHom := by
  rw [←hf.ideal]
  exact SubgroupEquations.contained_iff (U := hf.equations) (V := U)

def Opposite (f : G.SplitMap r) (U V : G.SubgroupEquations) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S],
    U.points S ⊓ V.points S = (f.hom S).range

variable [CharP K 2] (hf : f.ClosedImmersion) (hm : f.Maximal) (red : G.Reductive)
  (hu : U.SchemeBorel) (hv : V.SchemeBorel)

def flag (e : U.points K ⊓ V.points K = (f.hom K).range) : G.Flag :=
  ⟨r,hf.torus,hf.maximal_iff.mp hm,U.points K,V.points K,
    (U.schemeBorel_iff_ground.mp hu).2,(V.schemeBorel_iff_ground.mp hv).2,e⟩

include hf hm hu hv red in
theorem opposite_iff_ground :
    f.Opposite U V ↔ U.points K ⊓ V.points K = (f.hom K).range := by
  refine ⟨fun h => h K,fun e S _ _ => ?_⟩
  let := (U.schemeBorel_iff_ground.mp hu).1
  let := (V.schemeBorel_iff_ground.mp hv).1
  rw [U.points_eq_hull S,V.points_eq_hull S,hf.range S]
  obtain ⟨d⟩ := (flag hf hm hu hv e).data_exists red
  exact d.opposite_scheme red S

include hf hm hu hv red in
theorem opposite_ideal (e : f.Opposite U V) :
    U.ideal ⊔ V.ideal = RingHom.ker f.pull.toRingHom := by
  let := (U.schemeBorel_iff_ground.mp hu).1
  let := (V.schemeBorel_iff_ground.mp hv).1
  rw [U.ideal_eq_hull,V.ideal_eq_hull,f.ker_eq_hull]
  obtain ⟨d⟩ := (flag hf hm hu hv (e K)).data_exists red
  exact d.opposite_ideal red

include hf hm hu red in
theorem existsUnique_opposite (hte : f.InSubgroup U) :
    ∃! V : G.SubgroupEquations, V.SchemeBorel ∧ f.Opposite U V := by
  have h := (U.schemeBorel_iff_ground.mp hu).2
  obtain ⟨C,⟨hc,e⟩,uniq⟩ := hf.torus.existsUnique_opposite red (hf.maximal_iff.mp hm) h (hte K)
  let W := (borelEquiv G).symm ⟨C,hc⟩
  have hw : W.val.points K = C :=
    congrArg Subtype.val ((borelEquiv G).apply_symm_apply ⟨C,hc⟩)
  refine ⟨W.val,⟨W.property,(opposite_iff_ground hf hm red hu W.property).mpr ?_⟩,?_⟩
  · rw [hw]
    exact e
  rintro V ⟨hv,he⟩
  let := (V.schemeBorel_iff_ground.mp hv).1
  let := (W.val.schemeBorel_iff_ground.mp W.property).1
  exact SubgroupEquations.eq_iff_ground.mpr
    ((uniq _ ⟨(V.schemeBorel_iff_ground.mp hv).2,he K⟩).trans hw.symm)

end SplitMap
end
end CharTwo.AffineGroup
