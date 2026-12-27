import ProjBridgeSheaf

/-! The usual sections of O(n) on the projective model, written as
locally homogeneous fractions. Normalization on a standard chart
is division by the corresponding power of the chosen coordinate. -/
noncomputable section
namespace ProjBridge.Coordinates
open Char2Atlas TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (p : Coordinates T) {n m : ℕ}

theorem normalized {q : p.Model} (i : ι) (hi : q ∈ (p.modelChart i).domain) (n : ℕ) (z : E) :
    p.FractionAt n q z ↔ z / p.x i ^ n ∈ p.modelRings q := by
  obtain ⟨r,rfl⟩ := hi
  rw [(p.modelChart i).localRing]
  exact p.fraction_chart i r n z

def twists (n : ℕ) (W : Opens p.Model) : Submodule K (W → E) where
  carrier := {f | Locally f ∧ ∀ q : W, p.FractionAt n q.val (f q)}
  zero_mem' := by
    refine ⟨locally_const _,fun q => ?_⟩
    obtain ⟨i,hi⟩ := p.model_cover q.val
    rw [p.normalized i hi,Pi.zero_apply,zero_div]
    exact (p.modelRings q.val).zero_mem
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.map₂ hg.1 (· + ·),fun q => ?_⟩
    obtain ⟨i,hi⟩ := p.model_cover q.val
    rw [p.normalized i hi,Pi.add_apply,add_div]
    exact (p.modelRings q.val).add_mem ((p.normalized i hi _ _).mp (hf.2 q))
      ((p.normalized i hi _ _).mp (hg.2 q))
  smul_mem' := by
    intro k f hf
    refine ⟨hf.1.map (k • ·),fun q => ?_⟩
    obtain ⟨i,hi⟩ := p.model_cover q.val
    rw [p.normalized i hi,Pi.smul_apply,Algebra.smul_def,mul_div_assoc]
    exact (p.modelRings q.val).mul_mem ((p.modelRings q.val).algebraMap_mem k)
      ((p.normalized i hi _ _).mp (hf.2 q))

variable {W Z : Opens p.Model}

def twistRes (i : Z ≤ W) (f : p.twists n W) : p.twists n Z :=
  ⟨fun q => f.val (Opens.inclusion i q), f.property.1.restrict i,
    fun q => f.property.2 (Opens.inclusion i q)⟩

def twistMul (f : p.twists n W) (g : p.twists m W) : p.twists (n+m) W :=
  ⟨f.val * g.val, f.property.1.map₂ g.property.1 (· * ·), by
    intro q
    obtain ⟨i,hi⟩ := p.model_cover q.val
    rw [p.normalized i hi,Pi.mul_apply,pow_add,← div_mul_div_comm]
    exact (p.modelRings q.val).mul_mem ((p.normalized i hi _ _).mp (f.property.2 q))
      ((p.normalized i hi _ _).mp (g.property.2 q))⟩

def twistOne (W : Opens p.Model) : p.twists 0 W :=
  ⟨1, locally_const _,fun q => (p.model_mem _ _).mp (p.modelRings q.val).one_mem⟩

variable {Y : Type} [TopologicalSpace Y] [Nonempty ι] {P : GivenSheaf K E Y}
    (a : P.Cover T) (h : p.Overlaps a) {U : Opens Y}

theorem chart_normalized (i : ι) {y : Y} (hy : y ∈ (a.charts i).domain) (n : ℕ) (z : E) :
    p.FractionAt n (p.toModel a y) z ↔ z / p.x i ^ n ∈ P.stalks y := by
  obtain ⟨r,rfl⟩ := hy
  rw [p.toModel_chart,p.fraction_chart,(a.charts i).localRing]

def fromTwist (n : ℕ) (U : Opens Y) : p.twists n (p.image a h U) →ₗ[K] Power (p.hyperplane a) n U where
  toFun f := ⟨fun i => ⟨fun x => f.val (p.param a h U ⟨x.val,x.property.1⟩) / p.x i ^ n,
    (((p.locally_iff a h f.val).mp f.property.1).restrict inf_le_left).map (· / p.x i ^ n),
    fun x => (p.chart_normalized a i x.property.2 n _).mp
      (f.property.2 (p.param a h U ⟨x.val,x.property.1⟩))⟩,by
      intro i j y hy _ _
      let z := f.val (p.param a h U ⟨y,hy⟩)
      change z / p.x i ^ n = (p.x j / p.x i) ^ n * (z / p.x j ^ n)
      rw [div_pow,div_mul_div_comm,mul_comm (p.x j ^ n) z,
        mul_div_mul_right _ _ (pow_ne_zero n (p.nz j))]⟩
  map_add' _ _ := Power.ext fun _ _ => add_div _ _ _
  map_smul' k f := Power.ext fun i x => by
    let z := f.val (p.param a h U ⟨x.val,x.property.1⟩)
    change k • z / p.x i ^ n = k • (z / p.x i ^ n)
    rw [Algebra.smul_def,Algebra.smul_def,mul_div_assoc]

end ProjBridge.Coordinates
end
