import CharTwo.LocalSplit

/-!
# The two successive cohomology rings

The quadratic differential descends through the cycles and
boundaries of the linear one. The second page here is the actual
cohomology ring of the induced derivation on the first cohomology
ring. Its zero criterion is expressed on polynomial representatives.
-/
namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial
variable {ι K : Type} [Field K] [CharP K 2] (P : Split ι K)

/-- The first page is the cohomology algebra of the linear part. -/
def E₁ := P.first.H

instance : CommRing P.E₁ := inferInstanceAs (CommRing P.first.H)
instance : Algebra K P.E₁ := inferInstanceAs (Algebra K P.first.H)

def firstEquiv : P.first.H ≃ₐ[K] P.E₁ := AlgEquiv.refl

def cls₁ : P.first.cycles →ₐ[K] P.E₁ := P.first.cls

omit [CharP K 2] in
theorem cls₁_surjective : Function.Surjective P.cls₁ := P.first.cls_surjective

omit [CharP K 2] in
theorem cls₁_eq_zero_iff {x : P.first.cycles} :
    P.cls₁ x = 0 ↔ ∃ y, P.d₀ y = x.val := P.first.cls_eq_zero_iff

omit [CharP K 2] in
theorem cls₁_eq_iff {x y : P.first.cycles} :
    P.cls₁ x = P.cls₁ y ↔ ∃ z, P.d₀ z = x.val - y.val := P.first.cls_eq_iff

omit [CharP K 2] in
theorem d₀_cycle (x : P.first.cycles) : P.d₀ x.val = 0 := x.property

def onCycles : P.first.cycles →ₗ[K] P.first.cycles where
  toFun x := ⟨P.d₁ x.val, by
    change P.d₀ (P.d₁ x.val) = 0
    rw [P.commute, P.d₀_cycle, map_zero]⟩
  map_add' x y := Subtype.ext (map_add P.d₁ x.val y.val)
  map_smul' c x := Subtype.ext (P.d₁.toLinearMap.map_smul c x.val)

@[simp] theorem onCycles_val (x : P.first.cycles) : (P.onCycles x).val = P.d₁ x.val := rfl

def descentData :
    {f : P.first.cycles →ₗ[K] P.E₁ // P.cls₁.toLinearMap.ker ≤ f.ker} :=
  ⟨P.cls₁.toLinearMap.comp P.onCycles, by
    intro x hx
    obtain ⟨y, hy⟩ := P.cls₁_eq_zero_iff.mp hx
    apply P.cls₁_eq_zero_iff.mpr
    refine ⟨P.d₁ y, ?_⟩
    change P.d₀ (P.d₁ y) = P.d₁ x.val
    rw [P.commute, show P.d₀ y = x.val from hy]⟩

def onFirst : P.E₁ →ₗ[K] P.E₁ :=
  LinearMap.liftOfSurjective (f := P.cls₁.toLinearMap) P.cls₁_surjective P.descentData

theorem onFirst_cls (x : P.first.cycles) :
    P.onFirst (P.cls₁ x) = P.cls₁ (P.onCycles x) := by
  let e := LinearMap.liftOfSurjective (f := P.cls₁.toLinearMap) (M₃ := P.E₁)
    P.cls₁_surjective
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply P.descentData)) x

/-- The actual induced differential of the first page. -/
def induced : Differential K P.E₁ where
  d := {
    toLinearMap := P.onFirst
    map_one_eq_zero' := by
      rw [← map_one P.cls₁, P.onFirst_cls]
      exact (congrArg P.cls₁ (show P.onCycles 1 = 0 from
        Subtype.ext (P.d₁.map_one_eq_zero))).trans (map_zero _)
    leibniz' := by
      intro a b
      obtain ⟨x, rfl⟩ := P.cls₁_surjective a
      obtain ⟨y, rfl⟩ := P.cls₁_surjective b
      rw [← map_mul, P.onFirst_cls, P.onFirst_cls, P.onFirst_cls, smul_eq_mul, smul_eq_mul,
        ← map_mul, ← map_mul, ← map_add]
      exact congrArg P.cls₁ (Subtype.ext (P.d₁.leibniz x.val y.val)) }
  sq := by
    intro a
    obtain ⟨x, rfl⟩ := P.cls₁_surjective a
    change P.onFirst (P.onFirst (P.cls₁ x)) = 0
    rw [P.onFirst_cls, P.onFirst_cls]
    exact (congrArg P.cls₁ (show P.onCycles (P.onCycles x) = 0 from
        Subtype.ext (P.square₁ _))).trans (map_zero _)

/-- The second page carries multiplication of polynomial representatives. -/
abbrev E₂ := P.induced.H

theorem induced_cls (x : P.first.cycles) :
    P.induced.d (P.cls₁ x) = P.cls₁ (P.onCycles x) := P.onFirst_cls x

/-- Representatives giving classes of the iterated cohomology ring. -/
def Closed (x : Q ι K) : Prop := P.d₀ x = 0 ∧ ∃ y, P.d₁ x = P.d₀ y

theorem closed_iff {x : Q ι K} (hx : P.d₀ x = 0) :
    P.Closed x ↔ P.cls₁ ⟨x, hx⟩ ∈ P.induced.cycles := by
  rw [Differential.mem_cycles, P.induced_cls, P.cls₁_eq_zero_iff]
  exact ⟨fun ⟨_, y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨hx, y, hy.symm⟩⟩

def rep (x : Q ι K) (hx : P.Closed x) : P.induced.cycles :=
  ⟨P.cls₁ ⟨x, hx.1⟩, (P.closed_iff hx.1).mp hx⟩

def label (x : Q ι K) (hx : P.Closed x) : P.E₂ := P.induced.cls (P.rep x hx)

theorem label_surjective (a : P.E₂) : ∃ x hx, P.label x hx = a := by
  obtain ⟨z, rfl⟩ := P.induced.cls_surjective a
  obtain ⟨y, hy⟩ := P.cls₁_surjective z.val
  have h : P.Closed y.val := (P.closed_iff (P.d₀_cycle y)).mpr (hy.symm ▸ z.property)
  exact ⟨y.val, h, congrArg P.induced.cls (Subtype.ext hy)⟩

theorem label_zero_iff {x : Q ι K} (hx : P.Closed x) :
    P.label x hx = 0 ↔ ∃ c e, P.d₀ e = 0 ∧ x = P.d₀ c + P.d₁ e := by
  rw [label, Differential.cls_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨e, rfl⟩ := P.cls₁_surjective a
    rw [P.induced_cls] at ha
    obtain ⟨c, hc⟩ := P.cls₁_eq_iff.mp (show P.cls₁ ⟨x, hx.1⟩ =
      P.cls₁ (P.onCycles e) from ha.symm)
    exact ⟨c, e.val, P.d₀_cycle e, (sub_eq_iff_eq_add.mp hc.symm)⟩
  · rintro ⟨c, e, he, h⟩
    refine ⟨P.cls₁ ⟨e, he⟩, ?_⟩
    rw [P.induced_cls]
    symm
    apply P.cls₁_eq_iff.mpr
    exact ⟨c, (sub_eq_iff_eq_add.mpr h).symm⟩

theorem label_add {x y : Q ι K} (hx : P.Closed x) (hy : P.Closed y) (h : P.Closed (x+y)) :
    P.label (x+y) h = P.label x hx + P.label y hy := by
  unfold label
  rw [← map_add]
  apply congrArg P.induced.cls
  apply Subtype.ext
  let a : P.first.cycles := ⟨x, hx.1⟩
  let b : P.first.cycles := ⟨y, hy.1⟩
  exact map_add P.cls₁ a b

theorem label_mul {x y : Q ι K} (hx : P.Closed x) (hy : P.Closed y) (h : P.Closed (x*y)) :
    P.label (x*y) h = P.label x hx * P.label y hy := by
  unfold label
  rw [← map_mul]
  apply congrArg P.induced.cls
  apply Subtype.ext
  let a : P.first.cycles := ⟨x, hx.1⟩
  let b : P.first.cycles := ⟨y, hy.1⟩
  exact map_mul P.cls₁ a b

end
end CharTwo.Local.Split
