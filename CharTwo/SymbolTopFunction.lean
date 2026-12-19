import CharTwo.SymbolBiMatrix

/-!
# Normalized top coefficients

A normalized highest section gives a two-sided highest function by
right translation by the longest representative. It is nonzero on
the entire big cell. Its matrix coefficient at the matching weight
is exactly the exterior product of the two normalized sections.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {W : Weights K (G.Point K) Λ} (B : BigCell W) {i : Λ × Λ}

/-- Membership in the open cell used for the evaluation argument. -/
def Open (y : G.Point K) : Prop :=
  ∃ u ∈ W.upper, ∃ t ∈ W.torus, ∃ v ∈ W.upper, y = u⁻¹*t⁻¹*B.n*v

theorem highest_open {y : G.Point K} (hy : B.Open y) {a : A}
    (ha : B.weights.Highest G.biaction i a) (hn : B.n.eval a = 1) : y.eval a ≠ 0 := by
  obtain ⟨u,hu,t,ht,v,hv,rfl⟩ := hy
  change G.regular a (u⁻¹*t⁻¹*B.n*v) ≠ 0
  rw [B.highest_cell ha _ hu _ ht _ hv,hn,mul_one]
  intro h
  have he := (W.mem_eig _).mp (B.upper_left ha).1 t ht
  rw [h,zero_smul] at he
  have hz := congrArg (G.regularL t⁻¹) he
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hz
  rw [hz,map_zero] at hn
  exact zero_ne_one hn

def top {j : Λ} (s : NormalSection W j) : A := G.regularR B.n s.f.property.1.choose

theorem top_regular {j : Λ} (s : NormalSection W j) (g : G.Point K) :
    G.regular (B.top s) g = s.f.val (g*B.n) := by
  rw [top,G.regular_right]
  exact congrFun (show G.regular s.f.property.1.choose = s.f.val from
    s.f.property.1.choose_spec) _

theorem top_normal {j : Λ} (s : NormalSection W j) : B.n.eval (B.top s) = 1 := by
  change G.regular _ B.n = _
  rw [top_regular,B.square_one,s.norm]

theorem top_left {j : Λ} (s : NormalSection W j) : W.Highest G.regularL j (B.top s) := by
  have h := s.highest B.oppositeCell B.normalizes
  constructor
  · intro t ht
    apply B.regular_injective
    funext g
    rw [G.regular_left,top_regular,mul_assoc,map_smul,Pi.smul_apply,top_regular]
    exact congrArg (fun a : G.Induced W j => a.val (g*B.n)) ((W.mem_eig _).mp h.1 t ht)
  · intro u hu
    apply B.regular_injective
    funext g
    rw [G.regular_left,top_regular,mul_assoc,top_regular]
    exact congrArg (fun a : G.Induced W j => a.val (g*B.n)) (h.2 u hu)

theorem translate_id (g t : G.Point K) :
    g*t*B.n = g*B.n*(B.n*t⁻¹*B.n)⁻¹ := by
  rw [mul_inv_rev,mul_inv_rev,inv_inv,B.inv,← mul_assoc,← mul_assoc,
    mul_assoc g B.n B.n,B.square_one,mul_one]

theorem top_right (hm : B.Matched i) (s : NormalSection W i.1) :
    W.Highest G.regularR i.2 (B.top s) := by
  constructor
  · intro t ht
    apply B.regular_injective
    funext g
    rw [G.regular_right,top_regular,B.translate_id,
      s.f.property.2.2 _ _ (B.torus _ ht),map_smul,Pi.smul_apply,top_regular,hm t ht]
    rfl
  · intro u hu
    apply B.regular_injective
    funext g
    rw [G.regular_right,top_regular,B.translate_id,
      s.f.property.2.1 _ _ (B.opposite _ (B.upper_inv _ hu)),top_regular]

theorem top_highest (hm : B.Matched i) (s : NormalSection W i.1) :
    B.weights.Highest G.biaction i (B.top s) :=
  B.highest_iff.mpr ⟨B.top_left s,B.top_right hm s⟩

theorem top_in_stage {n : ℕ} (hm : B.Matched i) (hh : B.weights.ht i = 2*n)
    (s : NormalSection W i.1) : B.top s ∈ (B.stages (n+1)).space := by
  have he := B.highest_level _ (B.top_highest hm s)
  rw [hh,← heightCut_succ] at he
  exact he

theorem matrix_upper_left {a : A} (ha : B.weights.Highest G.biaction i a)
    (x y u : G.Point K) (hu : u ∈ W.upper) :
    B.decomposition.matrix B.test i a (u⁻¹*x,y) = B.decomposition.matrix B.test i a (x,y) := by
  have he := B.matrix_act B.test i a (u,1) (x,y)
  rw [ha.2 _ ⟨hu,B.unit.upper⟩] at he
  change _ = B.decomposition.matrix B.test i a (u⁻¹*x,(1 : G.Point K)⁻¹*y) at he
  rw [inv_one,one_mul] at he
  exact he.symm

theorem matrix_upper_right {a : A} (ha : B.weights.Highest G.biaction i a)
    (x y u : G.Point K) (hu : u ∈ W.upper) :
    B.decomposition.matrix B.test i a (x,u⁻¹*y) = B.decomposition.matrix B.test i a (x,y) := by
  have he := B.matrix_act B.test i a (1,u) (x,y)
  rw [ha.2 _ ⟨B.unit.upper,hu⟩] at he
  change _ = B.decomposition.matrix B.test i a ((1 : G.Point K)⁻¹*x,u⁻¹*y) at he
  rw [inv_one,one_mul] at he
  exact he.symm

theorem matrix_at_one {a : A} (ha : B.weights.Highest G.biaction i a)
    (hn : B.n.eval a = 1) : B.decomposition.matrix B.test i a (1,1) = 1 := by
  change B.decomposition.matrix B.test i a 1 = _
  rw [Weights.Split.matrix_apply,inv_one,map_one,one_apply_eq_self,
    B.decomposition.proj_same ha.1]
  exact hn

theorem matrix_product {a : A} (ha : B.weights.Highest G.biaction i a)
    (hn : B.n.eval a = 1) (l : NormalSection W i.1) (r : NormalSection W i.2)
    (x y : G.Point K) :
    B.decomposition.matrix B.test i a (x,y) = l.f.val x * r.f.val y := by
  have h := B.highest_level a ha
  let f : G.Induced W i.1 := ⟨_,B.left_induced B.test i a h y⟩
  let g : G.Induced W i.2 := ⟨_,B.right_induced B.test i a h 1⟩
  have hf := l.line B.oppositeCell f (fun u hu =>
    Subtype.ext (funext fun x => B.matrix_upper_left ha x y u hu))
  have hg := r.line B.oppositeCell g (fun u hu =>
    Subtype.ext (funext fun y => B.matrix_upper_right ha 1 y u hu))
  have h1 : g.val 1 = 1 := B.matrix_at_one ha hn
  rw [h1,one_smul] at hg
  change f.val x = _
  have hf1 : f.val 1 = r.f.val y := congrArg (fun a : G.Induced W i.2 => a.val y) hg
  rw [hf,hf1]
  exact mul_comm _ _

end
end CharTwo.AffineGroup.BigCell
