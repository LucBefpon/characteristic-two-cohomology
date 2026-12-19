import CharTwo.VertexTorusEquations

/-!
# Diagonal characters and polynomial restrictions

On the diagonal subgroup every Laurent monomial extends to a
matrix coefficient polynomial. Conversely, the restrictions of
regular functions are Laurent sums. In particular every coordinate
on a torus inside the diagonal subgroup is a single diagonal character.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol MvPolynomial
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r s : ℕ}
    {π : Action K (G.Point K) V} {b b' : Module.Basis (Fin n) K V}
    {H : Subgroup (G.Point K)} {T : G.Torus r}

structure InBasis (π : Action K (G.Point K) V) (b : Module.Basis (Fin n) K V)
    (T : G.Torus r) where
  t : TorusPoints K r →* TorusPoints K n
  eval : ∀ u, π (T.τ u) = diagonal b (t u)

theorem inBasis_of (h : ∀ g ∈ T.τ.range, ∃ z, π g = diagonal b' z) :
    Nonempty (InBasis π b' T) := by
  choose t ht using fun u => h (T.τ u) ⟨u,rfl⟩
  refine ⟨⟨{ toFun := t, map_one' := ?_, map_mul' := ?_ },ht⟩⟩
  · exact diagonal_injective b' (by rw [← ht,map_one,map_one,map_one])
  intro u v
  exact diagonal_injective b' (by rw [← ht,map_mul,map_mul,ht,ht,map_mul])

private theorem select_character {L : Type} [Group L] (f : L →* Kˣ)
    (t : L →* TorusPoints K n) (S : Finset (Lattice n)) (c : Lattice n → K)
    (h : ∀ u, (f u : K) = ∑ a ∈ S, c a * (character a (t u) : K)) :
    ∃ a, ∀ u, character a (t u) = f u := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have he := h 1
    rw [map_one,Units.val_one,Finset.sum_empty] at he
    exact (one_ne_zero he).elim
  | @insert i S hi ih =>
    by_cases he : ∀ u, character i (t u) = f u
    · exact ⟨i,he⟩
    obtain ⟨z,hz⟩ := not_forall.mp he
    let d := (f z : K) - (character i (t z) : K)
    have hd : d ≠ 0 := sub_ne_zero.mpr (fun e => hz (Units.ext e.symm))
    apply ih (fun a => (c a * ((character a (t z) : K) - (character i (t z) : K))) / d)
    intro u
    apply mul_right_cancel₀ hd
    calc
      _ = (f (u*z) : K) - (f u : K) * (character i (t z) : K) := by
        rw [map_mul,Units.val_mul]
        unfold d
        ring
      _ = ∑ a ∈ S, c a * (character a (t (u*z)) : K) -
          (∑ a ∈ S, c a * (character a (t u) : K)) * (character i (t z) : K) := by
        rw [h,h,Finset.sum_insert hi,Finset.sum_insert hi,map_mul,character_mul,Units.val_mul]
        ring
      _ = _ := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul,character_mul,Units.val_mul,mul_right_comm (_ / d),div_mul_cancel₀ _ hd]
        ring

namespace MatrixModel

variable (M : MatrixModel π b)

include M

theorem diagonal_expansion (b' : Module.Basis (Fin n) K V) (a : A) :
    ∃ (S : Finset (Lattice n)) (c : Lattice n → K),
      ∀ (g : G.Point K) (z : TorusPoints K n), π g = diagonal b' z →
        g.eval a = ∑ j ∈ S, c j * (character j z : K) := by
  obtain ⟨p,rfl⟩ := M.onto a
  obtain ⟨S,hS⟩ := polynomial_band (unitBand n) p
  let f := fun i z => entries b (diagonal b' z) i
  have hf (i : Fin n × Fin n) : f i ∈ band K (unitBand n) :=
    diagonal_band b' (b i.2) (b.coord i.1)
  obtain ⟨c,hc⟩ := band_expansion (hS f hf)
  refine ⟨S,c,fun g z he => ?_⟩
  rw [M.eval_poly,he]
  exact hc z

theorem lift_coefficient (b' : Module.Basis (Fin n) K V) (i : Fin n) :
    ∃ a : A, ∀ (g : G.Point K) (z : TorusPoints K n), π g = diagonal b' z →
      g.eval a = (z i : K) := by
  obtain ⟨a,ha⟩ := M.reg (b'.coord i) (b' i)
  refine ⟨a,fun g z he => ?_⟩
  rw [ha,he,diagonal_apply,map_smul]
  simp [Module.Basis.coord_apply]

theorem lift_diagonal (b' : Module.Basis (Fin n) K V) (w : Lattice n) :
    ∃ a : A, ∀ (g : G.Point K) (z : TorusPoints K n), π g = diagonal b' z →
      g.eval a = (character w z : K) := by
  have item (i : Fin n) : ∃ a : A, ∀ (g : G.Point K) (z : TorusPoints K n),
      π g = diagonal b' z → g.eval a = ((z i) ^ (w i) : Kˣ) := by
    obtain ⟨a,ha⟩ := M.lift_coefficient b' i
    rcases le_total 0 (w i) with hi|hi
    · refine ⟨a ^ (w i).natAbs,fun g z he => ?_⟩
      rw [map_pow,ha g z he,← Units.val_pow_eq_pow_val,← zpow_natCast,Int.natAbs_of_nonneg hi]
    refine ⟨G.σ a ^ (w i).natAbs,fun g z he => ?_⟩
    rw [map_pow,← Point.inv_eval,ha _ _ (diagonal_inverse he),← Units.val_pow_eq_pow_val,
      ← zpow_natCast,Int.natCast_natAbs,abs_of_nonpos hi,Pi.inv_apply,zpow_neg,inv_zpow,inv_inv]
  choose a ha using item
  refine ⟨∏ i, a i,fun g z he => ?_⟩
  simp only [map_prod,ha _ _ _ he,character,Units.coe_prod]

theorem split_coordinate (e : InBasis π b' T) (i : Fin r) :
    ∃ a : Lattice n, ∀ u, character a (e.t u) = u i := by
  obtain ⟨a,ha⟩ := T.coordinates i
  obtain ⟨S,c,hc⟩ := M.diagonal_expansion b' a
  exact select_character (Pi.evalMonoidHom _ i) e.t S c fun u =>
    (ha u).symm.trans (hc _ _ (e.eval u))

theorem weight [Infinite K] (e : InBasis π b' T) (a : Lattice n) :
    ∃ w : Lattice r, ∀ u, character a (e.t u) = character w u := by
  let f : TorusPoints K r →* Kˣ :=
    { toFun u := character a (e.t u)
      map_one' := by rw [map_one,character_one]
      map_mul' u v := by rw [map_mul,character_mul] }
  obtain ⟨x,hx⟩ := M.lift_diagonal b' a
  exact (T.characters f ⟨x,fun u => hx _ _ (e.eval u)⟩).exists

end MatrixModel

end CharTwo.AffineGroup.Torus
