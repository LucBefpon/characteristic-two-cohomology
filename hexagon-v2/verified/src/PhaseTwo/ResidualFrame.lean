import PhaseTwo.ResidualWeight

/-!
# Fixing torus coordinates in a neighborhood of the identity

Take normalized eigenfunctions for the coordinate characters and their
inverses. After inverting their pairwise products one can translate
uniquely to the slice where all positive coordinates equal one.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [Infinite K] {r : ℕ} {T : G.Torus r} {a b : A} {i j : Lattice r}

omit [Infinite K] in
theorem Weight.inv (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K))
    (ha : Weight T i a) : Weight T (-i) (G.σ a) := by
  intro t
  apply hs
  intro g
  have h := congrArg g⁻¹.eval (ha t⁻¹)
  rw [translate,map_inv,map_smul,character_inv] at h
  rw [translate,← Point.inv_eval,mul_inv_rev,← Subgroup.mem_center_iff.mp
    (hc (T.τ.range.inv_mem ⟨t,rfl⟩)) g⁻¹,h,map_smul,character_neg,Point.inv_eval]

theorem torus_central (hs : G.separating) (hc : T.τ.range ≤ Subgroup.center (G.Point K))
    (t : Fin r → Rˣ) : T.splitMap.hom R t ∈ Subgroup.center (G.Point R) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [← (split T).sum_proj a,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := weight_component T j a
  have he := (hw.inv hs hc).test x⁻¹ t⁻¹
  rw [← Point.inv_eval,map_inv,← mul_inv_rev,inv_inv,← Point.inv_eval,inv_inv] at he
  rw [he,hw.test]
  simp

omit [Infinite K] in
theorem Weight.prod {α : Type} (s : Finset α) {v : α → A} {k : α → Lattice r}
    (h : ∀ m ∈ s, Weight T (k m) (v m)) :
    Weight T (∑ m ∈ s, k m) (∏ m ∈ s, v m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using weight_one T
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm,Finset.prod_insert hm]
    exact (h m (Finset.mem_insert_self _ _)).mul (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

structure Frame (T : G.Torus r) where
  u : Fin r → A
  v : Fin r → A
  up : ∀ k, Weight T (Torus.chartIndex k) (u k)
  down : ∀ k, Weight T (-Torus.chartIndex k) (v k)
  u_one : ∀ k, G.ε (u k) = 1
  v_one : ∀ k, G.ε (v k) = 1

theorem frame_exists (T : G.Torus r) : Nonempty (Frame T) := by
  choose u hu he using homogeneous T
  exact ⟨⟨u ∘ Torus.chartIndex,fun k => u (-Torus.chartIndex k),fun _ => hu _,fun _ => hu _,
    fun _ => he _,fun _ => he _⟩⟩

namespace Frame
variable (d : Frame T)

def pair (k : Fin r) : G.rightInvariants T.τ.range :=
  ⟨d.u k * d.v k,(d.up k).cancel (d.down k)⟩

def disc : G.rightInvariants T.τ.range := ∏ k, d.pair k

omit [Infinite K] in
theorem pair_one (k : Fin r) : G.ε (d.pair k).val = 1 := by
  change G.ε (d.u k * d.v k) = 1
  rw [map_mul,d.u_one,d.v_one,mul_one]

omit [Infinite K] in
theorem disc_one : G.ε d.disc.val = 1 := by
  change (G.ε.comp (G.rightInvariants T.τ.range).val) d.disc = 1
  rw [disc,map_prod]
  exact Finset.prod_eq_one fun k _ => d.pair_one k

omit [Infinite K] in
theorem units {p : G.rightInvariants T.τ.range →ₐ[K] R}
    (h : IsUnit (p d.disc)) (k : Fin r) : IsUnit (p (d.pair k)) := by
  rw [disc,map_prod,IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ k)

def Fixed (x : G.Point R) : Prop := ∀ k, x.eval (d.u k) = 1

theorem adjust (x : G.Point R) (h : ∀ k, IsUnit (x.eval (d.u k))) :
    ∃ t : Fin r → Rˣ, d.Fixed (x * T.splitMap.hom R t) := by
  refine ⟨fun k => (h k).unit⁻¹, fun k => ?_⟩
  rw [(d.up k).test,Torus.chartIndex_eval]
  exact (h k).unit.inv_val

theorem invariant_test (x : G.Point R) (t : Fin r → Rˣ)
    {a : A} (ha : a ∈ G.rightInvariants T.τ.range) :
    (x * T.splitMap.hom R t).eval a = x.eval a := by
  rw [(zero_iff.mpr ha).test]
  simp
end Frame

end
end PhaseTwo.Residual
