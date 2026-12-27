import Char2AtlasReducedGerms

/-!
The pushforward of the reduced closed subscheme sheaf. Use locally liftable
families of classes in quotient stalks, so sections need no global lifts.
-/
namespace Char2Atlas.Reduced
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}
    {U V W : Opens Y} {y : Y}

def Lifts (f : ∀ x : U, Fibre L Z x.val) (i : V ≤ U) (s : Sec L V) : Prop :=
  ∀ (z : Y) (hz : z ∈ V), f ⟨z, i hz⟩ = atPoint L Z hz s

def Liftable (f : ∀ x : U, Fibre L Z x.val) : Prop :=
  ∀ y ∈ U, ∃ (V : Opens Y) (_ : y ∈ V) (i : V ≤ U) (s : Sec L V), Lifts f i s

variable {f g : ∀ x : U, Fibre L Z x.val}

theorem Lifts.shrink {i : V ≤ U} {s : Sec L V} (h : Lifts f i s) (j : W ≤ V) :
    Lifts f (j.trans i) (restrict j s) :=
  fun z hz => h z (j hz)

theorem Liftable.pair (hf : Liftable f) (hg : Liftable g) (hy : y ∈ U) :
    ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U) (s t : Sec L W), Lifts f i s ∧ Lifts g i t := by
  obtain ⟨V, hv, i, s, hs⟩ := hf y hy
  obtain ⟨W, hw, j, t, ht⟩ := hg y hy
  exact ⟨V ⊓ W, ⟨hv, hw⟩, inf_le_left.trans i, _, _, hs.shrink inf_le_left,
    ht.shrink inf_le_right⟩

def sections (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) (U : Opens Y) :
    Subring (∀ x : U, Fibre L Z x.val) where
  carrier := {f | Liftable f}
  zero_mem' _ h := ⟨U, h, le_rfl, 0, fun _ _ => (map_zero _).symm⟩
  one_mem' _ h := ⟨U, h, le_rfl, 1, fun _ _ => (map_one _).symm⟩
  add_mem' := by
    intro f g hf hg y hy
    obtain ⟨W, hw, i, s, t, hs, ht⟩ := Liftable.pair hf hg hy
    refine ⟨W, hw, i, s + t, fun z hz => ?_⟩
    rw [Pi.add_apply, hs z hz, ht z hz, map_add]
  mul_mem' := by
    intro f g hf hg y hy
    obtain ⟨W, hw, i, s, t, hs, ht⟩ := Liftable.pair hf hg hy
    refine ⟨W, hw, i, s * t, fun z hz => ?_⟩
    rw [Pi.mul_apply, hs z hz, ht z hz, map_mul]
  neg_mem' := by
    intro f hf y hy
    obtain ⟨W, hw, i, s, hs⟩ := hf y hy
    refine ⟨W, hw, i, -s, fun z hz => ?_⟩
    rw [Pi.neg_apply, hs z hz, map_neg]

abbrev Sections (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)]
    (Z : Set Y) (U : Opens Y) := ↥(sections L Z U)

theorem ext {s t : Sections L Z U} (h : ∀ x, s.val x = t.val x) : s = t :=
  Subtype.ext (funext h)

def res (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) (i : V ≤ U) : Sections L Z U →+* Sections L Z V where
  toFun s := ⟨fun x => s.val (Opens.inclusion i x), by
    intro y hy
    obtain ⟨W, hw, j, t, he⟩ := s.property y (i hy)
    let k : W ⊓ V ≤ W := inf_le_left
    exact ⟨W ⊓ V, ⟨hw, hy⟩, inf_le_right, restrict k t, fun _ h => he _ h.1⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem res_comp (i : V ≤ U) (j : W ≤ V) (s : Sections L Z U) :
    res L Z j (res L Z i s) = res L Z (j.trans i) s := rfl

theorem res_id (s : Sections L Z U) : res L Z le_rfl s = s := rfl

/-- The quotient morphism is locally surjective by construction. -/
def reduce (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)] (Z : Set Y) (U : Opens Y) : Sec L U →+* Sections L Z U where
  toFun s := ⟨fun x => atPoint L Z x.property s,
    fun _ h => ⟨U, h, le_rfl, s, fun _ _ => rfl⟩⟩
  map_zero' := ext fun _ => map_zero _
  map_one' := ext fun _ => map_one _
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_mul' _ _ := ext fun _ => map_mul _ _ _

theorem natural (i : V ≤ U) (s : Sec L U) :
    res L Z i (reduce L Z U s) = reduce L Z V (restrict i s) := rfl

theorem local_lift (s : Sections L Z U) (hy : y ∈ U) :
    ∃ (V : Opens Y) (_ : y ∈ V) (i : V ≤ U) (t : Sec L V), res L Z i s = reduce L Z V t := by
  obtain ⟨V, hv, i, t, ht⟩ := s.property y hy
  exact ⟨V, hv, i, t, ext fun x => ht x.val x.property⟩

theorem kernel (rep : Representatives L) (Z : Set Y) (U : Opens Y) :
    RingHom.ker (reduce L Z U) = vanishing L Z U := by
  apply Ideal.ext
  intro s
  rw [RingHom.mem_ker]
  constructor
  · intro h
    apply mem_vanishing.mpr
    rintro ⟨y, hy⟩ hz
    have he : atPoint L Z hy s = 0 := congrArg (fun v : Sections L Z U => v.val ⟨y, hy⟩) h
    obtain ⟨W, hw, i, hh⟩ := (zero_iff rep _ _).mp he
    exact mem_vanishing.mp hh ⟨y, hw⟩ hz
  · intro h
    exact ext fun x => (zero_iff rep x.property s).mpr ⟨U, x.property, le_rfl, h⟩

theorem sheaf {ι : Type*} (W : ι → Opens Y) (sub : ∀ i, W i ≤ U)
    (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : ∀ i, Sections L Z (W i))
    (agree : ∀ i j, res L Z (inf_le_left : W i ⊓ W j ≤ W i) (s i) = res L Z inf_le_right (s j)) :
    ∃! t : Sections L Z U, ∀ i, res L Z (sub i) t = s i := by
  classical
  choose a ha using cover
  let f := fun x : U => (s (a x)).val ⟨x.val, ha x⟩
  have he (x : U) (i : ι) (h : x.val ∈ W i) : f x = (s i).val ⟨x.val, h⟩ :=
    congrArg (fun z : Sections L Z (W (a x) ⊓ W i) => z.val ⟨x.val, ha x, h⟩) (agree (a x) i)
  have hl : Liftable f := by
    intro y hy
    let x : U := ⟨y, hy⟩
    obtain ⟨V, hv, j, t, ht⟩ := (s (a x)).property _ (ha x)
    exact ⟨V, hv, j.trans (sub _), t, fun z hz => (he ⟨z, sub (a x) (j hz)⟩ (a x) (j hz)).trans (ht z hz)⟩
  refine ⟨⟨f, hl⟩, fun i => ext fun x => he _ i x.property, fun v hv => ext fun x => ?_⟩
  exact congrArg (fun z : Sections L Z (W (a x)) => z.val ⟨x.val, ha x⟩) (hv (a x))


theorem onto_germs (rep : Representatives L) (a : Fibre L Z y) :
    ∃ (U : Opens Y) (h : y ∈ U) (s : Sections L Z U), s.val ⟨y, h⟩ = a := by
  obtain ⟨U, h, t, he⟩ := onto rep a
  exact ⟨U, h, reduce L Z U t, he⟩

theorem eq_germ_iff (rep : Representatives L) (hy : y ∈ U) (hy' : y ∈ V)
    (s : Sections L Z U) (t : Sections L Z V) :
    s.val ⟨y, hy⟩ = t.val ⟨y, hy'⟩ ↔
      ∃ (W : Opens Y) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V), res L Z i s = res L Z j t := by
  constructor
  · intro he
    obtain ⟨W, hw, i, a, ha⟩ := s.property y hy
    obtain ⟨W', hw', j, b, hb⟩ := t.property y hy'
    obtain ⟨P, hp, k, l, h⟩ := (eq_iff rep hw hw' a b (Z := Z)).mp
      ((ha y hw).symm.trans (he.trans (hb y hw')))
    rw [← kernel rep, RingHom.mem_ker, map_sub, sub_eq_zero] at h
    refine ⟨P, hp, k.trans i, l.trans j, ext fun z => ?_⟩
    have hh := congrArg (fun v : Sections L Z P => v.val z) h
    exact (ha z.val (k z.property)).trans (hh.trans (hb z.val (l z.property)).symm)
  · rintro ⟨W, hw, i, j, h⟩
    exact congrArg (fun z : Sections L Z W => z.val ⟨y, hw⟩) h

end
end Char2Atlas.Reduced
