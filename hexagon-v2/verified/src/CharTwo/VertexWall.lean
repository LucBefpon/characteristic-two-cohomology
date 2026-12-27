import CharTwo.VertexRhoSquare

/-!
# Choosing one wall at a time

Given an arbitrary positive system with height function H, perturb the
original height function T to separate normalized root directions.
The root of largest T/H is a simple root for the current system.
It is positive for the original system whenever the two systems have
a positive root in common.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.Lattice
set_option autoImplicit false

theorem separating_height {r : ℕ} (S : Finset (Lattice r))
    (T : Lattice r →ₗ[ℤ] ℤ) :
    ∃ f : Lattice r →ₗ[ℤ] ℤ, Set.InjOn f (S : Set (Lattice r)) ∧
      ∀ x ∈ S, 0 < T x → 0 < f x := by
  obtain ⟨v,hv⟩ := separates S
  let g : Lattice r →ₗ[ℤ] ℤ := ⟨⟨fun x => Lattice.pair x v,fun a b => add_pair a b v⟩,
    fun n x => smul_pair n x v⟩
  let M := ∑ x ∈ S, |g x|
  let N := 2*M+1
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn : 0 < N := by unfold N;omega
  have hle (x) (hx : x ∈ S) : -M ≤ g x ∧ g x ≤ M :=
    abs_le.mp (Finset.single_le_sum (fun i _ => abs_nonneg (g i)) hx)
  let f := N • T + g
  have ha (x) : f x = N*T x + g x := rfl
  have hl (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : T x < T y) : f x < f y := by
    have hh := mul_le_mul_of_nonneg_left (by omega : T x+1 ≤ T y) hn.le
    rw [mul_add,mul_one] at hh
    rw [ha,ha]
    have := hle _ hx
    have := hle _ hy
    unfold N at *
    omega
  refine ⟨f,fun x hx y hy he => ?_,fun x hx hp => ?_⟩
  · have he' : T x = T y :=
      le_antisymm (le_of_not_gt fun h => (hl _ hy _ hx h).ne he.symm)
        (le_of_not_gt fun h => (hl _ hx _ hy h).ne he)
    rw [ha,ha,he',add_right_inj] at he
    exact hv hx hy he
  have hh := mul_le_mul_of_nonneg_left (by omega : 1 ≤ T x) hn.le
  rw [mul_one] at hh
  rw [ha]
  have := hle _ hx
  unfold N at *
  omega

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}

/-- An open chamber specified by integral inequalities. -/
structure Chamber (d : F.Data) where
  H : F.P →ₗ[ℤ] ℤ
  reg : ∀ a ∈ d.roots, H a ≠ 0

namespace Chamber
variable (C : d.Chamber)

def R : Finset F.P := (d.roots ∪ d.roots.image Neg.neg).filter fun x => 0 < C.H x

def rest : Finset ↥d.roots := Finset.univ.filter fun i => i.val ∈ C.R

abbrev total := ∑ b ∈ C.R, b

theorem mem : a ∈ C.R ↔ (a ∈ d.roots ∨ -a ∈ d.roots) ∧ 0 < C.H a := by
  rw [R,Finset.mem_filter,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨ha|⟨b,hb,rfl⟩,ht⟩
    · exact ⟨Or.inl ha,ht⟩
    exact ⟨Or.inr (by rwa [neg_neg]),ht⟩
  rintro ⟨ha|ha,ht⟩
  · exact ⟨Or.inl ha,ht⟩
  exact ⟨Or.inr ⟨-a,ha,neg_neg _⟩,ht⟩

theorem mem_rest (i : d.roots) : i ∈ C.rest ↔ i.val ∈ C.R :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

theorem pos (ha : a ∈ C.R) : 0 < C.H a := (C.mem.mp ha).2

theorem original (ha : a ∈ C.R) {T : F.P →ₗ[ℤ] ℤ}
    (hp : ∀ a ∈ d.roots, 0 < T a) (ht : 0 < T a) : a ∈ d.roots := by
  rcases (C.mem.mp ha).1 with h|h
  · exact h
  have := hp _ h
  rw [map_neg] at this
  omega

theorem one_ray (hr : d.NoDouble) (hp : d.PositiveHeights) (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (he : C.H a • b = C.H b • a) (ht : 0 < C.H a) : a = b := by
  have he' := congrArg d.linearHeight he
  rw [map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul] at he'
  have hv : d.linearHeight a • b = d.linearHeight b • a := by
    apply smul_right_injective F.P ht.ne'
    dsimp only
    rw [smul_comm,he,smul_smul,smul_smul,mul_comm (d.linearHeight a),← he']
  rcases le_total (d.height a) (d.height b) with h|h
  · exact hr.ray hp ha hb h hv
  exact (hr.ray hp hb ha h hv.symm).symm

theorem extreme (hp : d.PositiveHeights) (hr : d.NoDouble) (hne : C.rest.Nonempty) :
    ∃ (a : F.P) (T : F.P →ₗ[ℤ] ℤ), a ∈ d.roots ∧ a ∈ C.R ∧
      (∀ b ∈ C.R, T b*C.H a ≤ T a*C.H b) ∧
      ∀ b ∈ C.R, b ≠ a → T b*C.H a < T a*C.H b := by
  let S := d.roots ∪ ((d.roots ×ˢ d.roots).image fun p => C.H p.1 • p.2)
  obtain ⟨T,hinj,hp'⟩ := separating_height S d.linearHeight
  have ht (b) (hb : b ∈ d.roots) : 0 < T b := hp' _ (Finset.mem_union_left _ hb) (hp _ hb)
  obtain ⟨i,hi⟩ := hne
  have hi' := (C.mem_rest _).mp hi
  obtain ⟨a,ha,hm⟩ := C.R.exists_max_image (fun b => (T b : ℚ) / (C.H b : ℚ)) ⟨_,hi'⟩
  have hb (b) (hb : b ∈ C.R) : T b*C.H a ≤ T a*C.H b := by
    have h := (div_le_div_iff₀ (show 0 < (C.H b : ℚ) by exact_mod_cast C.pos hb)
      (show 0 < (C.H a : ℚ) by exact_mod_cast C.pos ha)).mp (hm _ hb)
    exact_mod_cast h
  have ha' : 0 < T a := (mul_pos_iff_of_pos_right (C.pos hi')).mp
    ((mul_pos (ht i.val i.property) (C.pos ha)).trans_le (hb _ hi'))
  have hroot := C.original ha ht ha'
  refine ⟨a,T,hroot,ha,hb,fun b hm' hba => lt_of_le_of_ne (hb b hm') fun he => ?_⟩
  have ht' : 0 < T b := (mul_pos_iff_of_pos_right (C.pos ha)).mp
    (he.symm ▸ mul_pos ha' (C.pos hm'))
  have hroot' := C.original hm' ht ht'
  have hS x y (hx : x ∈ d.roots) (hy : y ∈ d.roots) : C.H x • y ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  apply hba
  symm
  apply C.one_ray hr hp hroot hroot' _ (C.pos ha)
  apply hinj (hS _ _ hroot hroot') (hS _ _ hroot' hroot)
  rw [map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,mul_comm (C.H a),mul_comm (C.H b),he]

end Chamber
end CharTwo.AffineGroup.Flag.Data
