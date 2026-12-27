import CharTwo.LocalHighest
import CharTwo.LocalRootSeries
import CharTwo.SymbolTwoJetWeight

/-!
# Nonvanishing of the chosen root vectors

The first nonzero term of a one-parameter subgroup at the identity
is a tangent vector of the corresponding multiple of the parameter
weight. With reduced root support it must occur in degree one. The
rank-one identities themselves rule out a constant parameter.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}

namespace Parameter
open TwoJet
variable (p : F.Parameter a)

theorem degenerate [CharP K 2] (h : p.vector = 0)
    (hm : ∀ n : ℕ, 2 ≤ n → ∀ v : G.lie, F.T.Weight ((n : ℤ) • a) v → v = 0) :
    ∀ t : K, p.u t = 1 := by
  let P := Point.extend (second K) p.path
  have he (x y : K) : sample P x y = p.u y := by
    apply Point.ext
    apply AlgHom.ext
    intro u
    rw [sample,Point.extend_eval,show P = _ from rfl,Point.extend_eval,second_eval,
      ← Point.specializeAt_eval,p.path_at]
  have heq : Equivariant F 0 a P := fun t x y => by rw [he,he,p.scales]
  have h₀ : sample P 0 0 = 1 := (he _ _).trans p.zero
  have hz (k : ℕ) : Flat P k := by
    induction k with
    | zero => exact fun _ _ _ _ hh => (Nat.not_lt_zero _ hh).elim
    | succ k ih =>
      intro u i j hp hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | he'
      · exact ih u i j hp hlt
      change ((C (p.path.eval u)).coeff i).coeff j = 0
      rw [coeff_C]
      by_cases hi : i = 0
      · subst i
        rw [ite_eq_left rfl]
        by_cases hj' : j = 1
        · rw [hj',← p.vector_apply,h]
          rfl
        have hs : Flat P (0+j) := by rw [he']; exact ih
        have hw := tangent_weight heq h₀ hp hs
        rw [smul_zero,zero_add] at hw
        have hv := hm j (by omega) _ hw
        have hf := congrArg (fun w : G.lie => w.val.lin u) hv
        change ((C (p.path.eval u)).coeff 0).coeff j = 0 at hf
        rwa [coeff_C,ite_eq_left rfl] at hf
      · rw [ite_eq_right hi,coeff_zero]
  intro t
  apply Point.ext
  apply AlgHom.ext
  intro u
  have eq : p.path.eval u = C (G.ε u) := by
    ext j
    by_cases hj : j = 0
    · rw [hj,coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,Point.one_eval,
        Algebra.algebraMap_self_apply,coeff_C,ite_eq_left rfl]
    · have hn := hz (j+1) u 0 j (by omega) (by omega)
      change ((C (p.path.eval u)).coeff 0).coeff j = 0 at hn
      rw [coeff_C,ite_eq_left rfl] at hn
      rw [hn,coeff_C,ite_eq_right hj]
  rw [← p.path_at,Point.specializeAt_eval,eq,eval_C,Point.one_eval,Algebra.algebraMap_self_apply]

end Parameter

namespace Data

def NoDouble (d : F.Data) : Prop := ∀ a ∈ d.roots, a+a ∉ d.roots

omit [Infinite K] in
theorem NoDouble.multiple (h : d.NoDouble) (ha : a ∈ d.roots) (n : ℕ) (hn : 2 ≤ n) :
    (n : ℤ) • a ∉ d.roots := by
  intro hm
  have he := (d.reflection _ hm).1
  rw [smul_pair] at he
  have hle : (n : ℤ) ≤ 2 := Int.le_of_dvd (by decide) ⟨_,he.symm⟩
  rw [show (n : ℤ) = 1+1 by omega,add_smul,one_smul] at hm
  exact h a ha hm

theorem RootSupport.multiple (s : d.RootSupport) (h : d.NoDouble) (ha : a ∈ d.roots)
    (n : ℕ) (hn : 2 ≤ n) (v : G.lie) (hw : F.T.Weight ((n : ℤ) • a) v) : v = 0 := by
  have hp := s.positive a ha
  have hm : 0 < d.height ((n : ℤ) • a) := by
    rw [height,smul_pair]
    exact mul_pos (by omega) hp
  have he : (n : ℤ) • a ≠ 0 := fun hz => by rw [hz,d.height_zero] at hm; exact lt_irrefl _ hm
  by_contra hv
  have hs := (s _ he _ hv hw).resolve_left (h.multiple ha n hn)
  have hm' := s.positive _ hs
  rw [height,neg_pair] at hm'
  rw [height] at hm
  omega

namespace Root
variable (p : d.Root a) [CharP K 2]

omit [CharP K 2] in
theorem n_ne (ha : a ∈ d.roots) : p.n ≠ 1 := by
  intro hn
  have h := p.implements
  rw [hn] at h
  have he := d.reflection_neg a ha
  rw [h.unique Implements.one,one_apply_eq_self] at he
  have hf := congrArg (fun b => Lattice.pair b (d.coroot a)) he
  rw [neg_pair,(d.reflection a ha).1] at hf
  contradiction

theorem minus_nontrivial (ha : a ∈ d.roots) : p.minus.u 1 ≠ 1 := by
  intro h
  apply p.n_ne ha
  rw [p.representative,h,mul_one,← p.plus.add,CharTwo.add_self_eq_zero,p.plus.zero]

theorem plus_nontrivial (ha : a ∈ d.roots) : ¬∀ x, p.plus.u x = 1 := by
  intro h
  have he (z : Kˣ) : p.minus.u (z : K) = p.n * F.T.τ (cocharacter (d.coroot a) z) := by
    rw [p.gauss,h,one_mul,mul_one]
  have hn : p.minus.u 1 = p.n := by rw [p.gauss_one,h,one_mul,mul_one]
  have h₄ : (4:ℤ) = 0 := by
    apply powers_separate (K := K)
    intro z
    let t := cocharacter (d.coroot a) z
    have ht : F.T.τ t = p.minus.u (1+(z:K)) := by
      rw [p.minus.add,hn,he,← mul_assoc,
        show p.n * p.n = 1 from (congrArg (· * p.n) p.inv.symm).trans (inv_mul_cancel _),one_mul]
    have ht' : t*t = 1 := by
      apply F.T.injective
      rw [map_mul,ht,← p.minus.add,CharTwo.add_self_eq_zero,p.minus.zero,map_one]
    have hh := congrArg (character a) ht'
    rw [character_mul,character_one,show t = _ from rfl,character_pair,(d.reflection a ha).1,
      ← zpow_add] at hh
    exact hh
  contradiction

theorem plus_vector (s : d.RootSupport) (h : d.NoDouble) (ha : a ∈ d.roots) :
    p.plus.vector ≠ 0 :=
  fun he => p.plus_nontrivial ha (p.plus.degenerate he (s.multiple h ha))

theorem minus_vector (s : d.RootSupport) (h : d.NoDouble) (ha : a ∈ d.roots) :
    p.minus.vector ≠ 0 := by
  intro he
  apply p.minus_nontrivial ha
  apply p.minus.degenerate he
  intro n hn v hv
  have hw := p.implements.adjoint hv
  rw [map_smul,map_neg,d.reflection_neg a ha,neg_neg] at hw
  exact (localAdEquiv p.n).injective ((s.multiple h ha n hn _ hw).trans (map_zero _).symm)

end Root
end Data
end
end CharTwo.AffineGroup.Flag
