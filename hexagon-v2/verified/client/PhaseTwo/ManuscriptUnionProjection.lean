import PhaseTwo.ManuscriptUnionRestriction
import PhaseTwo.ManuscriptOrbitCommon

/-!
# The projection in Proposition 8.2

The set of labels for a reducible union need not be a monoid. The
quotient of the section algebra is characterized by its coefficients.
Two sums agree on restriction exactly when their sections agree at
every surviving label. We check this on arbitrary finite sums.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {u : d.UpperIso X} {v : d.HeightIso X}

theorem component_coeff (v : d.HeightIso X) (m : ℤ) (z : d.GrW X) :
    (d.heightFiltration X).component m z ∈ (d.heightFiltration X).grade m ∧
    ∀ i : d.Λ, d.height i.val = m →
      (v.equiv ((d.heightFiltration X).component m z)).val.coeff i =
        (v.equiv z).val.coeff i := by
  induction z using (d.heightFiltration X).induction with
  | zero => rw [map_zero]; exact ⟨Submodule.zero_mem _,fun _ _ => rfl⟩
  | add a b ha hb =>
    rw [map_add]
    refine ⟨Submodule.add_mem _ ha.1 hb.1,fun i hi => ?_⟩
    simp only [map_add,Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      ha.2 i hi,hb.2 i hi]
  | hom n x =>
    by_cases h : m = n
    · subst n
      rw [Increasing.component_term]
      exact ⟨⟨x,rfl⟩,fun _ _ => rfl⟩
    rw [Increasing.component_other _ h,map_zero]
    refine ⟨Submodule.zero_mem _,fun i hi => ?_⟩
    exact ((v.height n _).mpr ⟨x,rfl⟩ i (hi ▸ h)).symm

theorem gr_surjective (he : PointEquivariant X Y f) (h : RestrictionResult d X Y u v f) :
    Function.Surjective (grRes (d := d) he) := by
  intro z
  induction z using (d.heightFiltration Y).induction with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨c,rfl⟩ := ha
    obtain ⟨e,rfl⟩ := hb
    exact ⟨c+e,map_add _ _ _⟩
  | hom m x =>
    have hx : x.val ∈ d.W Y.rep m := x.property
    rw [← h.strict_W m] at hx
    obtain ⟨a,ha,heq⟩ := hx
    refine ⟨d.leading X m a ha,?_⟩
    rw [grRes_leading]
    exact congrArg ((d.heightFiltration Y).term m) (Subtype.ext heq)

theorem gr_kernel (he : PointEquivariant X Y f) (h : RestrictionResult d X Y u v f) (z : d.GrW X) :
    grRes he z = 0 ↔ ∀ i ∈ survivingWeights u f, (v.equiv z).val.coeff i = 0 := by
  have step (m : ℤ) :
      (d.heightFiltration Y).component m (grRes he z) = 0 ↔
      ∀ i : d.Λ, d.height i.val = m → i ∈ survivingWeights u f → (v.equiv z).val.coeff i = 0 := by
    obtain ⟨⟨x,hx⟩,hx'⟩ := component_coeff v m z
    rw [grRes_component,← hx,grRes_term,Increasing.term_zero_iff]
    change f x.val ∈ d.W Y.rep (m-1) ↔ _
    rw [h.gr_proj m x.val x.property]
    have eq (i : d.Λ) (hi : d.height i.val = m) :
        (v.equiv (d.leading X m x.val x.property)).val.coeff i = (v.equiv z).val.coeff i := by
      change (v.equiv ((d.heightFiltration X).term m x)).val.coeff i = _
      rw [hx,hx' i hi]
    exact ⟨fun e i hi a => (eq i hi).symm.trans (e i hi a),
      fun e i hi a => (eq i hi).trans (e i hi a)⟩
  constructor
  · intro h0 i hi
    exact (step (d.height i.val)).mp (by rw [h0,map_zero]) i rfl hi
  intro h0
  apply (d.heightFiltration Y).component_ext
  intro m
  rw [map_zero,step]
  exact fun i _ hi => h0 i hi

structure Projection (u : d.UpperIso X) (v : d.HeightIso X)
    (he : PointEquivariant X Y f) : Prop where
  restriction : RestrictionResult d X Y u v f
  surjective : Function.Surjective (grRes (d := d) he)
  coefficients : ∀ a b : d.GrW X, grRes he a = grRes he b ↔
    ∀ i ∈ survivingWeights u f, (v.equiv a).val.coeff i = (v.equiv b).val.coeff i

theorem projection (he : PointEquivariant X Y f) (h : RestrictionResult d X Y u v f) :
    Projection u v he := by
  refine ⟨h,gr_surjective he h,fun a b => ?_⟩
  rw [← sub_eq_zero,← map_sub,gr_kernel he h]
  simp only [map_sub,Subalgebra.coe_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero]

end
end PhaseTwo.ManuscriptUnion
