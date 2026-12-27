import PhaseTwo.ManuscriptDegreesParameters

/-! # Grouping the weight spaces along a homomorphism -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

def band (a : M) : Submodule K B where
  carrier := {x | ∀ i, u i ≠ a → (d.split (G.cupUntwist red.smooth).rep).proj i x = 0}
  add_mem' := fun h k i hi => by rw [map_add,h i hi,k i hi,add_zero]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun _ _ h i hi => by rw [map_smul,h i hi,smul_zero]

def select (a : M) (x : B) : B :=
  ∑ i ∈ (d.split (G.cupUntwist red.smooth).rep).support x, if u i = a then (d.split (G.cupUntwist red.smooth).rep).proj i x else 0

theorem proj_select (a : M) (x : B) (i : F.P) :
    (d.split (G.cupUntwist red.smooth).rep).proj i (select red d u a x) = if u i = a then (d.split (G.cupUntwist red.smooth).rep).proj i x else 0 := by
  rw [select,map_sum,Finset.sum_eq_single i]
  · split
    · exact (d.split (G.cupUntwist red.smooth).rep).proj_same ((d.split (G.cupUntwist red.smooth).rep).weight_proj i x)
    · exact map_zero _
  · intro j _ h
    split
    · exact (d.split (G.cupUntwist red.smooth).rep).proj_other h.symm ((d.split (G.cupUntwist red.smooth).rep).weight_proj j x)
    exact map_zero _
  intro h
  have hz : (d.split (G.cupUntwist red.smooth).rep).proj i x = 0 := (d.split (G.cupUntwist red.smooth).rep).zero_outside h
  rw [hz,ite_self,map_zero]

def pick (a : M) : B →ₗ[K] B where
  toFun := select red d u a
  map_add' x y := by
    apply sub_eq_zero.mp
    apply (d.split (G.cupUntwist red.smooth).rep).zero_of_proj
    intro i
    rw [map_sub,map_add,proj_select,proj_select,proj_select,map_add]
    split <;> simp
  map_smul' c x := by
    apply sub_eq_zero.mp
    apply (d.split (G.cupUntwist red.smooth).rep).zero_of_proj
    intro i
    rw [RingHom.id_apply,map_sub,map_smul,proj_select,proj_select,map_smul]
    split <;> simp

theorem pick_mem (a : M) (x : B) : pick red d u a x ∈ band red d u a := by
  intro i hi
  exact (proj_select red d u a x i).trans (ite_eq_right hi)

theorem pick_same {a : M} {x : B} (h : x ∈ band red d u a) : pick red d u a x = x := by
  apply sub_eq_zero.mp
  apply (d.split (G.cupUntwist red.smooth).rep).zero_of_proj
  intro i
  rw [map_sub,show pick red d u a x = select red d u a x from rfl,proj_select]
  split
  · exact sub_self _
  next hi => rw [h i hi,sub_self]

theorem pick_other {a b : M} {x : B} (h : x ∈ band red d u a) (hne : b ≠ a) :
    pick red d u b x = 0 := by
  apply (d.split (G.cupUntwist red.smooth).rep).zero_of_proj
  intro i
  rw [show pick red d u b x = select red d u b x from rfl,proj_select]
  split
  · next hi => exact h i (hi ▸ hne)
  rfl

theorem mem_band_of_weight {x : B} {i : F.P}
    (h : x ∈ d.weight (G.cupUntwist red.smooth).rep i) :
    x ∈ band red d u (u i) := fun _ hj => (d.split (G.cupUntwist red.smooth).rep).proj_other (fun he => hj (congrArg u he)) h

theorem pick_weight (a : M) {x : B} {i : F.P}
    (h : x ∈ d.weight (G.cupUntwist red.smooth).rep i) :
    pick red d u a x = if u i = a then x else 0 := by
  split
  · next he => rw [←he]; exact pick_same red d u (mem_band_of_weight red d u h)
  next he => exact pick_other red d u (mem_band_of_weight red d u h) (Ne.symm he)

theorem pick_times {b : M} {x : B} (h : x ∈ band red d u b) (a : M) (y : B) :
    pick red d u a (x*y) = x * pick red d u (a-b) y := by
  rw [←(d.split (G.cupUntwist red.smooth).rep).sum_proj x,Finset.sum_mul,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : u i = b
  · rw [←(d.split (G.cupUntwist red.smooth).rep).sum_proj y,Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pick_weight red d u a (d.weight_mul (G.cupUntwist red.smooth) ((d.split (G.cupUntwist red.smooth).rep).weight_proj i x) ((d.split (G.cupUntwist red.smooth).rep).weight_proj j y)),
      pick_weight red d u (a-b) ((d.split (G.cupUntwist red.smooth).rep).weight_proj j y),map_add,hi,add_comm b,←eq_sub_iff_add_eq,mul_ite,mul_zero]
  rw [h i hi,zero_mul,map_zero,zero_mul]

theorem band_mul {a b : M} {x y : B} (h : x ∈ band red d u a) (k : y ∈ band red d u b) :
    x*y ∈ band red d u (a+b) := by
  have t := pick_mem red d u (a+b) (x*y)
  rwa [pick_times red d u h,add_sub_cancel_left,pick_same red d u k] at t

theorem pick_degree {q : ℤ} {x : B} (h : x ∈ G.untwistGrading.part q) (a : M) :
    pick red d u a x ∈ G.untwistGrading.part q := by
  change select red d u a x ∈ _
  unfold select
  apply Submodule.sum_mem
  intro i _
  split
  · exact (d.split (G.cupUntwist red.smooth).rep).proj_mem (S := G.untwistGrading.part q) (fun g _ => untwistGrading_stable red.smooth q g) h i
  exact Submodule.zero_mem _

theorem zero_all {x : B} (h : ∀ a, pick red d u a x = 0) : x = 0 := by
  apply (d.split (G.cupUntwist red.smooth).rep).zero_of_proj
  intro i
  have he := proj_select red d u (u i) x i
  rw [ite_eq_left rfl] at he
  exact he.symm.trans ((congrArg ((d.split (G.cupUntwist red.smooth).rep).proj i) (h (u i))).trans (map_zero _))



theorem inert {k : ℕ} (hu : ∀ a, (2^k : ℕ) • u a = 0) (x : B) :
    x ^ (2^k) ∈ band red d u 0 := by
  let : IsDomain B := (d.cup_normalization red).2
  let := CharP.of_ringHom_of_ne_zero (algebraMap K B) 2 (by decide)
  rw [←iterateFrobenius_def,←(d.split (G.cupUntwist red.smooth).rep).sum_proj x,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [iterateFrobenius_def]
  have h : ((d.split (G.cupUntwist red.smooth).rep).proj i x)^(2^k) ∈ band red d u ((2^k : ℕ) • u i) := by
    clear hu
    induction k with
    | zero => simpa using mem_band_of_weight red d u ((d.split (G.cupUntwist red.smooth).rep).weight_proj i x)
    | succ k ih =>
      rw [pow_succ,mul_two,pow_add,add_smul]
      exact band_mul red d u ih ih
  rwa [hu] at h

def part (q : ℤ) (a : M) : Submodule K B := G.untwistGrading.part q ⊓ band red d u a

def project (q : ℤ) (a : M) : B →+ B :=
  (pick red d u a).toAddMonoidHom.comp (G.untwistGrading.proj q)

theorem projected (q : ℤ) (a : M) (x : B) :
    project red d u q a x ∈ part red d u q a :=
  ⟨pick_degree red d u (G.untwistGrading.homogeneous _ _) a,pick_mem red d u a _⟩

theorem fixed {q : ℤ} {a : M} {x : B} (hx : x ∈ part red d u q a) :
    project red d u q a x = x := by
  change pick red d u a (G.untwistGrading.proj q x) = x
  rw [G.untwistGrading.fixed hx.1,pick_same red d u hx.2]

theorem times {i : ℤ} {b : M} {x : B} (hx : x ∈ part red d u i b)
    (q : ℤ) (a : M) (y : B) :
    project red d u q a (x*y) = x * project red d u (q-i) (a-b) y := by
  change pick red d u a (G.untwistGrading.proj q (x*y)) = x * pick red d u (a-b) (G.untwistGrading.proj (q-i) y)
  rw [G.untwistGrading.times hx.1,pick_times red d u hx.2]

theorem zero_below {q : ℤ} (hq : q < 0) (a : M) : part red d u q a = ⊥ :=
  eq_bot_iff.mpr fun _ h => (Submodule.mem_bot _).mpr (G.untwistGrading.positive hq h.1)

theorem finite_part (q : ℤ) (a : M) : Module.Finite K (part red d u q a) := by
  by_cases h : q < 0
  · rw [zero_below red d u h]
    infer_instance
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  have : Module.Finite K (G.untwistGrading.part n) := by
    rw [untwistGrading_nat]
    exact cup_untwist_finite G n
  exact Submodule.finiteDimensional_of_le (show part red d u n a ≤ G.untwistGrading.part n from inf_le_left)

def Stable (I : Ideal B) : Prop :=
  ∀ x ∈ I, ∀ (q : ℤ) (a : M), project red d u q a x ∈ I

theorem Stable.over_ideal {I : Ideal B} {x : B} {i : ℤ} {b : M} (h : Stable red d u I)
    (hx : x ∈ part red d u i b) : Stable red d u (over I x) := by
  intro y hy q a
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw
  rw [map_add,times red d u hx]
  exact Submodule.mem_sup.mpr ⟨_,h _ hz _ _,_,Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩

end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
