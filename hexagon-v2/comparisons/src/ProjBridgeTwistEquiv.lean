import ProjBridgeTwist

/-! The exact O(n)-comparison, including all products, scalars,
restrictions and the unit. -/
noncomputable section
namespace ProjBridge.Coordinates
open Char2Atlas TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [Nonempty ι] (p : Coordinates T) (a : P.Cover T) (h : p.Overlaps a)
    {n m : ℕ} {U V : Opens Y}

def numerator (s : Power (p.hyperplane a) n U) (x : U) : E :=
  let i := (a.cover x.val).choose
  (s.val i).val ⟨x.val,x.property,(a.cover x.val).choose_spec⟩ * p.x i ^ n

omit [Nonempty ι] in
theorem numerator_at (s : Power (p.hyperplane a) n U) (x : U)
    (i : ι) (hi : x.val ∈ (a.charts i).domain) :
    p.numerator a s x = (s.val i).val ⟨x.val,x.property,hi⟩ * p.x i ^ n := by
  let j := (a.cover x.val).choose
  have hj := (a.cover x.val).choose_spec
  change (s.val j).val ⟨x.val,x.property,hj⟩ * p.x j ^ n = _
  rw [s.property j i x.val x.property hj hi]
  let z := (s.val i).val ⟨x.val,x.property,hi⟩
  change (p.x i / p.x j) ^ n * z * p.x j ^ n = z * p.x i ^ n
  rw [div_pow,mul_comm _ z,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero n (p.nz j))]

omit [Nonempty ι] in
theorem numerator_locally (s : Power (p.hyperplane a) n U) : Locally (p.numerator a s) := by
  intro x
  obtain ⟨i,hi⟩ := a.cover x.val
  obtain ⟨W,hw,hs,he⟩ := sec_locally (s.val i) ⟨x.val,x.property,hi⟩
  refine ⟨W,hw,hs.trans inf_le_left,fun y hy => ?_⟩
  rw [p.numerator_at a s x i hi,p.numerator_at a s y i (hs hy).2,he ⟨_,y.property,(hs hy).2⟩ hy]

def toTwist (s : Power (p.hyperplane a) n U) : p.twists n (p.image a h U) :=
  ⟨fun q => p.numerator a s ((p.param a h U).symm q), by
    apply (p.locally_iff a h _).mpr
    simp only [Equiv.symm_apply_apply]
    exact p.numerator_locally a s, by
    intro q
    obtain ⟨x,rfl⟩ := (p.param a h U).surjective q
    simp only [Equiv.symm_apply_apply]
    obtain ⟨i,hi⟩ := a.cover x.val
    apply (p.chart_normalized a i hi n _).mpr
    rw [p.numerator_at a s x i hi,mul_div_cancel_right₀ _ (pow_ne_zero n (p.nz i))]
    exact sec_mem (s.val i) ⟨x.val,x.property,hi⟩⟩

theorem twist_value (s : Power (p.hyperplane a) n U) (x : U)
    (i : ι) (hi : x.val ∈ (a.charts i).domain) :
    (p.toTwist a h s).val (p.param a h U x) =
      (s.val i).val ⟨x.val,x.property,hi⟩ * p.x i ^ n := by
  change p.numerator a s ((p.param a h U).symm (p.param a h U x)) = _
  rw [Equiv.symm_apply_apply,p.numerator_at a s x i hi]

theorem from_to (s : Power (p.hyperplane a) n U) :
    p.fromTwist a h n U (p.toTwist a h s) = s := by
  apply Power.ext
  intro i x
  change (p.toTwist a h s).val (p.param a h U ⟨x.val,x.property.1⟩) / p.x i ^ n = _
  rw [p.twist_value a h s ⟨x.val,x.property.1⟩ i x.property.2,mul_div_cancel_right₀ _ (pow_ne_zero n (p.nz i))]

theorem to_from (f : p.twists n (p.image a h U)) :
    p.toTwist a h (p.fromTwist a h n U f) = f := by
  apply Subtype.ext
  funext q
  obtain ⟨x,rfl⟩ := (p.param a h U).surjective q
  obtain ⟨i,hi⟩ := a.cover x.val
  rw [p.twist_value a h _ x i hi]
  exact div_mul_cancel₀ _ (pow_ne_zero n (p.nz i))

def twistEquiv (n : ℕ) (U : Opens Y) :
    Power (p.hyperplane a) n U ≃ₗ[K] p.twists n (p.image a h U) :=
  LinearEquiv.symm {
    __ := p.fromTwist a h n U
    invFun := p.toTwist a h
    left_inv := p.to_from a h
    right_inv := p.from_to a h }

theorem twist_natural (i : V ≤ U) (s : Power (p.hyperplane a) n U) :
    p.twistEquiv a h n V (Power.res i s) =
      p.twistRes (p.image_mono a h i) (p.twistEquiv a h n U s) := by
  apply Subtype.ext
  funext q
  obtain ⟨x,rfl⟩ := (p.param a h V).surjective q
  obtain ⟨j,hj⟩ := a.cover x.val
  exact (p.twist_value a h (Power.res i s) x j hj).trans
    (p.twist_value a h s (Opens.inclusion i x) j hj).symm

theorem twist_multiply (s : Power (p.hyperplane a) n U) (t : Power (p.hyperplane a) m U) :
    p.twistEquiv a h (n+m) U (Power.mul s t) =
      p.twistMul (p.twistEquiv a h n U s) (p.twistEquiv a h m U t) := by
  apply Subtype.ext
  funext q
  obtain ⟨x,rfl⟩ := (p.param a h U).surjective q
  obtain ⟨i,hi⟩ := a.cover x.val
  let u := p.param a h U x
  change (p.toTwist a h (Power.mul s t)).val u =
    (p.toTwist a h s).val u * (p.toTwist a h t).val u
  rw [p.twist_value a h _ x i hi,p.twist_value a h _ x i hi,p.twist_value a h _ x i hi,pow_add,
    mul_mul_mul_comm]
  rfl

theorem twist_scalar (b : P.obj U) (s : Power (p.hyperplane a) n U) (q : p.image a h U) :
    (p.twistEquiv a h n U (b • s)).val q =
      (p.structureEquiv a h U b : Sec p.modelRings (p.image a h U)).val q *
        (p.twistEquiv a h n U s).val q := by
  obtain ⟨x,rfl⟩ := (p.param a h U).surjective q
  obtain ⟨i,hi⟩ := a.cover x.val
  change (p.toTwist a h (b • s)).val _ = _ * (p.toTwist a h s).val _
  rw [p.twist_value a h _ x i hi,p.twist_value a h _ x i hi,p.structure_value,Power.scale_val,mul_assoc]

theorem twist_unit (U : Opens Y) :
    p.twistEquiv a h 0 U (Power.unit _ U) = p.twistOne (p.image a h U) := by
  apply Subtype.ext
  funext q
  obtain ⟨x,rfl⟩ := (p.param a h U).surjective q
  obtain ⟨i,hi⟩ := a.cover x.val
  exact (p.twist_value a h (Power.unit _ U) x i hi).trans (by rw [pow_zero,mul_one]; rfl)

end ProjBridge.Coordinates
end
