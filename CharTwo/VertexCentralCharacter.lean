import CharTwo.SymbolCentralHeight
import CharTwo.VertexCanonicalLine

/-!
# Characters on the torus trivial on central points

For each basic cocharacter multiply all its transforms by the finite
reflection group. This norm is exactly the central cocharacter already
constructed from the integral action. Taking roots in the ground field
therefore handles all torus points, even when the central isogeny is
inseparable. The argument uses no classification.
-/

noncomputable section
namespace CharTwo

open CharTwo.Lattice
set_option autoImplicit false

namespace Lattice
variable {K I : Type} [Field K] {r : ℕ}

theorem character_unit (t : TorusPoints K r) (k : Fin r) : character (unitVector k) t = t k := by
  unfold character unitVector
  rw [Finset.prod_eq_single k]
  · rw [Pi.single_eq_same,zpow_one]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,zpow_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem pair_unit (a : Lattice r) (k : Fin r) : pair a (unitVector k) = a k := by
  unfold pair unitVector
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same,mul_one]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,mul_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem prod_units (t : TorusPoints K r) : ∏ k, cocharacter (unitVector k) (t k) = t := by
  funext i
  rw [Finset.prod_apply,Finset.prod_eq_single i]
  · rw [cocharacter,unitVector,Pi.single_eq_same,zpow_one]
  · intro j _ hj
    rw [cocharacter,unitVector,Pi.single_eq_of_ne (Ne.symm hj),zpow_zero]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem zpow_sum (S : Finset I) (z : Kˣ) (f : I → ℤ) :
    z ^ (∑ i ∈ S, f i) = ∏ i ∈ S, z ^ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty,zpow_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,ih]

theorem cocharacter_pow (a : Lattice r) (z : Kˣ) (n : ℕ) :
    cocharacter a (z^n) = (cocharacter a z)^n := by
  funext i
  rw [Pi.pow_apply,cocharacter,cocharacter,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]

theorem roots_units [IsAlgClosed K] (z : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∃ y : Kˣ, y^n = z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) hn
  have hne : u ≠ 0 := fun he => z.ne_zero (by rw [← hu,he,zero_pow hn.ne'])
  exact ⟨Units.mk0 u hne,Units.ext (by rw [Units.val_pow_eq_pow_val];exact hu)⟩

end Lattice

namespace AffineGroup

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} (χ : G.Point K →* K)

theorem unipotent_character [CharP K 2] {g : G.Point K} (h : ∃ n : ℕ, g ^ (2 ^ n : ℕ) = 1) :
    χ g = 1 := by
  obtain ⟨n,hn⟩ := h
  apply iterateFrobenius_inj K 2 n
  rw [iterateFrobenius_def,← map_pow,hn,map_one,map_one]

theorem character_conjugate (g t : G.Point K) : χ (g⁻¹*t*g) = χ t := by
  rw [map_mul,map_mul,mul_comm (χ g⁻¹),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

variable [Infinite K]

theorem Flag.Data.central_character (d : F.Data) (k : Fin F.rank) (z : Kˣ) :
    χ (F.T.τ (cocharacter (d.central k) z)) =
      χ (F.T.τ (cocharacter (unitVector k) z)) ^ Fintype.card d.reflections := by
  let t := cocharacter (unitVector k) z
  have e (w : d.reflections) : ∃ u : TorusPoints K F.rank, χ (F.T.τ u) = χ (F.T.τ t) ∧
      ∀ a, character (w.val a) t = character a u := by
    obtain ⟨n,hn⟩ := d.reflections_normalize w.property
    obtain ⟨u,hu,ha⟩ := hn t
    exact ⟨u,by rw [← hu,character_conjugate],ha⟩
  choose u hu he using e
  have hm : cocharacter (d.central k) z = ∏ w, u w := by
    funext j
    rw [cocharacter,Flag.Data.central,zpow_sum,Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro w _
    have h := he w (unitVector j)
    rwa [character_unit,show t = cocharacter (unitVector k) z by rfl,
      character_pair,pair_unit] at h
  rw [hm]
  change (χ.comp F.T.τ) (∏ w, u w) = _
  rw [map_prod]
  simp only [MonoidHom.comp_apply,hu,Finset.prod_const,Finset.card_univ]
  rfl

theorem Flag.Data.RootGroups.torus_trivial [IsAlgClosed K] (r : d.RootGroups)
    (B : BigCell d.weights) (hz : ∀ g : G.Point K, (∀ a, g*a = a*g) → χ g = 1)
    {t : G.Point K} (ht : t ∈ F.T.τ.range) : χ t = 1 := by
  obtain ⟨t,rfl⟩ := MonoidHom.mem_range.mp ht
  change (χ.comp F.T.τ) t = 1
  rw [← prod_units t,map_prod]
  apply Finset.prod_eq_one
  intro k _
  obtain ⟨z,he⟩ := roots_units (t k) (Fintype.card_pos (α := d.reflections))
  rw [← he,cocharacter_pow,map_pow,MonoidHom.comp_apply,← d.central_character χ]
  exact hz _ (fun a => r.central B a k z)

theorem central_conjugate (B : BigCell d.weights) {g : G.Point K} (h : ∀ a, g*a = a*g) :
    conjugate g = Hom.id G := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  apply B.regular_injective
  funext x
  have hb : base K g = g := by
    apply Point.ext
    exact AlgHom.ext fun y => Algebra.algebraMap_self_apply _
  change ((conjugate g).point x).eval a = x.eval a
  rw [conjugate_point,hb,mul_assoc,← h,inv_mul_cancel_left]

theorem cup_central [CharP K 2] [Algebra.FiniteType K A] (B : BigCell d.weights)
    {g : G.Point K} (h : ∀ a, g*a = a*g) (x : G.H) : G.cupAction.act g x = x := by
  rw [G.cup_act,actH,central_conjugate B h,Hom.pullH_id]
  rfl

end AffineGroup
end CharTwo
