import CharTwo.FiberRoots
import CharTwo.VertexRightFields
import CharTwo.VertexCentralCharacter

/-!
# Principal matrix coefficients and extracting integral roots

A normalized semi-invariant on the cell is recorded as an element of
the coordinate algebra. The weight can be divided whenever the function
has a normalized root. This uses the divisibility of the torus and the
two-power order of the unipotent elements.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

namespace Lattice
variable {r : ℕ}

theorem character_nsmul (n : ℕ) (a : Lattice r) (t : TorusPoints K r) :
    character (n • a) t = character a t ^ n := by
  induction n with
  | zero => rw [zero_smul,character_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,character_add,ih,pow_succ]

theorem character_pow (a : Lattice r) (t : TorusPoints K r) (n : ℕ) :
    character a (t^n) = character a t ^ n := by
  induction n with
  | zero => rw [pow_zero,character_one,pow_zero]
  | succ n ih => rw [pow_succ,character_mul,ih,pow_succ]

end Lattice

namespace Symbol
variable {H : Type} [Group H] {g : H} (ρ : Action K H A) {x : A}

theorem power_scalar {c : K} (h : ρ g x = c • x) (n : ℕ) : ρ (g^n) x = c^n • x := by
  induction n with
  | zero => rw [pow_zero,map_one,one_apply_eq_self,pow_zero,one_smul]
  | succ n ih =>
    rw [pow_succ,map_mul,mul_apply_eq_comp,h,map_smul,ih,smul_smul,mul_comm,pow_succ]

variable [IsAlgClosed K] [IsDomain A] {m : ℕ}

theorem power_lift (hm : 0 < m) {c : K} (he : (ρ g x)^m = (c • x)^m) :
    ρ (g^m) x = c^m • x := by
  obtain ⟨a,ha,h⟩ := scalar_of_powers K hm he
  rw [smul_smul] at h
  rw [power_scalar _ h,mul_pow,ha,one_mul]

theorem unipotent_lift [CharP K 2] (hg : ∃ n : ℕ, g^(2^n : ℕ) = 1)
    (hm : 0 < m) (he : (ρ g x)^m = x^m) : ρ g x = x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  obtain ⟨c,_,hc⟩ := scalar_of_powers K hm he
  obtain ⟨n,hn⟩ := hg
  have h := power_scalar ρ hc (2^n)
  rw [hn,map_one,one_apply_eq_self] at h
  have h1 : c = 1 := by
    apply iterateFrobenius_inj K 2 n
    rw [iterateFrobenius_def,map_one]
    exact smul_left_injective K hx (h.symm.trans (one_smul K x).symm)
  rw [hc,h1,one_smul]

end Symbol

namespace AffineGroup.Flag
open CharTwo.AffineGroup.Cartier Symbol
variable {G : AffineGroup K A} {F : G.Flag} {a b : F.P} {x y : A}

/-- An actual regular function equal to the indicated torus character
on the product of the upper, toral and lower subgroups. -/
structure Minor (F : G.Flag) (a : F.P) (x : A) : Prop where
  norm : G.ε x = 1
  upper : ∀ u ∈ F.U, G.regularL u x = x
  torus : Eigen F (-a) x
  lower : Lower F x

def Realized (F : G.Flag) (a : F.P) : Prop := ∃ x : A, F.Minor a x

namespace Minor

theorem nonzero (h : F.Minor a x) : x ≠ 0 := by
  intro he
  exact zero_ne_one ((map_zero G.ε).symm.trans ((congrArg G.ε he.symm).trans h.norm))

theorem at_product (h : F.Minor a x) {u v : G.Point K} (hu : u ∈ F.U)
    (t : TorusPoints K F.rank) (hv : v ∈ F.Uminus) :
    (u*F.T.τ t*v).eval x = (character (-a) t : K) := by
  rw [← G.regular_apply,← G.regular_right,h.lower v hv,← G.regular_right,h.torus t,
    map_smul,Pi.smul_apply,smul_eq_mul]
  have he := congrArg (fun z => G.regular z 1) (h.upper _ (unipotents_inv hu))
  change G.regular (G.regularL u⁻¹ x) 1 = G.regular x 1 at he
  rw [regular_left,inv_inv,mul_one,G.regular_one,h.norm] at he
  rw [he,mul_one]

theorem induced [Infinite K] {d : F.Data} (h : F.Minor a x) (sep : G.separating) :
    x ∈ d.inducedSpace a := (induced_iff sep).mpr ⟨h.torus,h.lower⟩

theorem one (F : G.Flag) : F.Minor 0 (1 : A) where
  norm := map_one _
  upper u _ := map_one (Arc.leftPull u)
  torus t := by rw [neg_zero,character_zero,Units.val_one,one_smul];exact map_one (G.rightPull _)
  lower u _ := map_one (G.rightPull u)

theorem mul (h : F.Minor a x) (k : F.Minor b y) : F.Minor (a+b) (x*y) where
  norm := by rw [map_mul,h.norm,k.norm,mul_one]
  upper u hu := by
    rw [show G.regularL u (x*y) = G.regularL u x * G.regularL u y from map_mul (Arc.leftPull u) x y,
      h.upper u hu,k.upper u hu]
  torus t := by
    rw [show G.regularR (F.T.τ t) (x*y) = G.regularR (F.T.τ t) x * G.regularR (F.T.τ t) y from
        map_mul (G.rightPull _) x y,h.torus,k.torus,neg_add,character_add,Units.val_mul,
      mul_smul,smul_mul_assoc,mul_smul_comm]
  lower u hu := by
    rw [show G.regularR u (x*y) = G.regularR u x * G.regularR u y from map_mul (G.rightPull u) x y,
      h.lower u hu,k.lower u hu]

theorem pow (h : F.Minor a x) (n : ℕ) : F.Minor (n • a) (x^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact one _
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul h

variable [CharP K 2] [IsAlgClosed K] [IsDomain A]

theorem root {n : ℕ} (hn : 0 < n) (h : F.Minor (n • a) (x^n)) (hx : G.ε x = 1) :
    F.Minor a x where
  norm := hx
  upper u hu := by
    apply unipotent_lift G.regularL hu.2 hn
    exact (map_pow (Arc.leftPull u) x n).symm.trans (h.upper u hu)
  lower u hu := by
    apply unipotent_lift G.regularR hu.2 hn
    exact (map_pow (G.rightPull u) x n).symm.trans (h.lower u hu)
  torus t := by
    choose s hs using fun i => roots_units (t i) hn
    have ht : s^n = t := funext fun i => (Pi.pow_apply s n i).trans (hs i)
    rw [← ht,map_pow,character_pow,Units.val_pow_eq_pow_val]
    apply power_lift G.regularR hn
    rw [← show G.regularR (F.T.τ s) (x^n) = (G.regularR (F.T.τ s) x)^n from
        map_pow (G.rightPull _) _ _,h.torus,← smul_neg,character_nsmul,
      Units.val_pow_eq_pow_val,smul_pow]

end Minor

namespace Realized

theorem zero (F : G.Flag) : F.Realized 0 := ⟨1,Minor.one _⟩

theorem add (h : F.Realized a) (k : F.Realized b) : F.Realized (a+b) := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨_,hy⟩ := k
  exact ⟨_,hx.mul hy⟩

theorem nsmul (h : F.Realized a) (n : ℕ) : F.Realized (n • a) := by
  obtain ⟨_,hx⟩ := h
  exact ⟨_,hx.pow n⟩

end Realized
end AffineGroup.Flag
end
end CharTwo
