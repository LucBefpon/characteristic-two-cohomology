import AstraSprint.OrbitCone

/-!
# Recovering the internal degree on each face

The older restriction comparison is an isomorphism graded by height.
Here we show that the actual comparison on the quotient is also graded
in the cohomological degree. This supplies the filtered deformation
input of the Section 11 numerator theorem.
-/

noncomputable section

namespace CharTwo.AstraSprint.Orbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Transfer
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000

section Compare

variable {K C R : Type} [Field K] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}

/-- If each homogeneous source element has homogeneous representatives
and internal projections preserve filtration levels, the graded
isomorphism also reflects homogeneity. -/
def associated_of_forward (J : Increasing K R) (e : C ≃ₐ[K] J.Gr)
    (hb : J.space (-1) = ⊥)
    (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)
    (hp : ∀ m q x, x ∈ J.space m → L.proj q x ∈ J.space m)
    (hf : ∀ q z, HC q z → ∀ m, ∃ x : J.space m, HR q x.val ∧
      J.term m x = J.component m (e z)) :
    Associated K J HC HR where
  equiv := e
  bottom := hb
  induced q z := by
    refine ⟨hf q z, ?_⟩
    intro hz
    apply (G.fixed_iff q z).mp
    apply e.injective
    apply J.component_ext
    intro m
    obtain ⟨x, hx, hex⟩ := hz m
    choose y hy hey using fun r => hf r (G.proj r z) (G.homogeneous r z) m
    obtain ⟨T, hT⟩ := G.decompose z
    have hsum : J.term m (∑ r ∈ T, y r) = J.term m x := by
      rw [map_sum, hex]
      simp_rw [hey]
      rw [← map_sum, ← map_sum, hT]
    have hdiff := (J.term_eq_iff _ _).mp hsum
    have hd := hp _ q _ hdiff
    let u : J.space m := ⟨L.proj q (∑ r ∈ T, y r).val, hp m q _ (∑ r ∈ T, y r).property⟩
    have hu : J.term m u = J.term m x := by
      apply (J.term_eq_iff _ _).mpr
      rw [map_sub, L.fixed hx] at hd
      exact hd
    have hpure : u = ∑ r ∈ T, if q = r then y r else 0 := by
      apply Subtype.ext
      change L.proj q (∑ r ∈ T, y r).val = _
      rw [Submodule.coe_sum, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [L.on_pure (hy r)]
      split <;> rfl
    rw [← hex, ← hu, hpure, map_sum]
    conv_lhs => rw [← hT, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [G.on_pure (G.homogeneous r z)]
    split
    · exact (hey r).symm
    · rw [map_zero, map_zero, map_zero]

end Compare

section Restriction

variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {V : G.AlgebraAction B} {Z : G.AlgebraAction C} {res : B →ₐ[K] C}
  {HB : ℤ → B → Prop} {HC : ℤ → C → Prop}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem proj_preserves_W (d : F.Data) (L : Grading (algebraMap K B) HB)
    (hstab : ∀ q g x, HB q x → HB q (V.rep.onPoints g x))
    (m q : ℤ) (x : B) (hx : x ∈ d.W V.rep m) :
    L.proj q x ∈ d.W V.rep m := by
  let f : B →ₗ[K] B := { __ := L.proj q, map_smul' := fun c y => L.smul c q y }
  apply (d.split _).level_map (d.split _) f _ hx
  intro g y
  rw [V.act_rep, V.act_rep]
  exact proj_map L (V.act g) L (fun j b h => by rw [← V.act_rep]; exact hstab j g b h) q y

/-- Upgrade the height-only face comparison to one graded by internal degree.
No projection on the quotient, or graded lift out of it, is postulated. -/
def face_associated [IsReduced C] (red : G.Reductive) (u : d.UpperIso V)
    (v : d.HeightIso V) (heq : PointEquivariant V Z res)
    (hhab : HaboushPowerLift d V Z res) {J : Finset F.P}
    (hJ : OppositionStable d J)
    (hface : ∀ i : d.Λ, i ∈ survivingWeights u res ↔ i.val ∈ face d J)
    (L : Grading (algebraMap K B) HB) (M : Grading (algebraMap K C) HC)
    (hstab : ∀ q g x, HB q x → HB q (V.rep.onPoints g x))
    (hdeg : ∀ q x, HB q x → HC q (res x))
    (hcart : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece V (L.part q) z) :
    Associated K (d.heightFiltration Z) (faceDegreePart d J) HC := by
  let E := restriction_face_transfer red u v heq hhab hJ hface
  let D := v.associated L hcart
  have hr := prop_restriction_general red u v heq hhab
  refine associated_of_forward _ E.equiv E.bottom (faceDegreeGrading d J) M ?_ ?_
  · intro m q y hy
    change y ∈ d.W Z.rep m at hy
    rw [← hr.strict_W] at hy
    obtain ⟨x, hx, e⟩ := hy
    change res x = y at e
    rw [← e, proj_map L res M hdeg]
    exact heq.map_W (proj_preserves_W d L hstab m q x hx)
  · intro q z hz m
    have hf : d.degreePart q (faceIncl d J z) := (faceIncl_degree d J q z).mpr hz
    obtain ⟨x, hx, he⟩ := (D.induced _ _).mp hf m
    refine ⟨⟨res x.val, heq.map_W x.property⟩, hdeg q x.val hx, ?_⟩
    change (d.heightFiltration Z).term m ⟨res x.val, _⟩ =
      (d.heightFiltration Z).component m (grRes heq (D.equiv (faceIncl d J z)))
    rw [← grRes_term heq m x, he, grRes_component]

end Restriction

section Cup

variable {K A S : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {Y : G.AlgebraAction S} {π : G.Cone →ₐ[K] S}

/-- For the actual restriction, only highest-vector lifting is needed.
The internal-degree comparison descends from the cup ring. -/
theorem face_split [IsDomain S] (red : G.Reductive)
    (he : (G.coneAction red.smooth).Equivariant Y π)
    (hπ : Function.Surjective π)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom))
    (u : d.UpperIso (G.cupUntwist red.smooth))
    (hhab : HaboushPowerLift d (G.cupUntwist red.smooth) (firstUntwist Y red.smooth) (restrictU he))
    {J : Finset F.P} (hJ : OppositionStable d J)
    (hface : ∀ i : d.Λ, i ∈ survivingWeights u (restrictU he) ↔ i.val ∈ face d J) :
    Function.Surjective (restrictU he) ∧
    Nonempty (Transfer.Split K (faceDegreePart d J)
      (fun q (z : Untwist K Y.firstInvariants) => firstPart Y π q z.val)) := by
  let _ : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  obtain ⟨v, hv⟩ := (theoremB K G red F d).cohomological
  have hi := restrictU_equivariant he
  have hs := (prop_restriction_general red u v hi hhab).surjective
  let L := firstGrading red he hπ hcone hs
  have hc : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist red.smooth) (G.untwistGrading.part q) z := by
    intro q z
    rw [G.untwistGrading_nat]
    exact hv q z
  let E := face_associated red u v hi hhab hJ hface G.untwistGrading L.untwist
    (untwistGrading_stable red.smooth)
    (fun q x hx => restrictCup_pure he red q x.val hx) hc
  exact ⟨hs, ⟨E.split (faceDegreeGrading d J) L.untwist⟩⟩

/-- A route from the geometric kernel-filtration theorem alone. The face
and the graded splitting are outputs here. -/
theorem face_split_of_good_kernel [IsDomain S] (red : G.Reductive)
    (he : (G.coneAction red.smooth).Equivariant Y π)
    (hπ : Function.Surjective π)
    (hcone : IsHomogeneousConeIdeal G (RingHom.ker π.toRingHom))
    (hgood : GoodFiltrationSub d (G.cupUntwist red.smooth).rep
      (LinearMap.ker (restrictU he).toLinearMap)) :
    ∃ J : Finset F.P, OppositionStable d J ∧
      (∀ u : d.UpperIso (G.cupUntwist red.smooth),
        ∀ i : d.Λ, i ∈ survivingWeights u (restrictU he) ↔ i.val ∈ face d J) ∧
      Function.Surjective (restrictU he) ∧
      Nonempty (Transfer.Split K (faceDegreePart d J)
        (fun q (z : Untwist K Y.firstInvariants) => firstPart Y π q z.val)) := by
  let _ : IsDomain (Untwist K Y.firstInvariants) := inferInstanceAs (IsDomain Y.firstInvariants)
  let _ := ((theoremA K).at_group G red).cohomology_ring.domain
  let _ : IsDomain (Untwist K G.H) := inferInstanceAs (IsDomain G.H)
  let hhab := haboushPowerLift_of_squares_and_good_ker red
    (restrictU_equivariant he) (restrictU_hits_squares he hπ) hgood
  obtain ⟨u⟩ := (theoremB K G red F d).cohomology_weights.upper
  obtain ⟨v⟩ := (theoremB K G red F d).cohomology_weights.height
  obtain ⟨_, J, ⟨hJ, hface, _⟩, _⟩ :=
    prop_restriction red u v (restrictU_equivariant he) hhab
  refine ⟨J, hJ, ?_, face_split red he hπ hcone u hhab hJ hface⟩
  intro u' i
  rw [← hface]
  have hmap (a b : d.UpperIso (G.cupUntwist red.smooth))
      (hi : i ∈ survivingWeights a (restrictU he)) :
      i ∈ survivingWeights b (restrictU he) := by
    have hc := upperFixed_eq_smul_highestVec b (highestVec_weight a i)
    intro hn
    apply hi
    rw [hc, Subalgebra.coe_smul, map_smul, hn, smul_zero]
  exact ⟨hmap u' u, hmap u u'⟩

end Cup

end CharTwo.AstraSprint.Orbit
