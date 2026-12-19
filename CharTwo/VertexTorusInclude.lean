import CharTwo.VertexTorusPrimitive

/-!
# From diagonal subgroup points to an embedded torus

A lattice homomorphism on diagonal entries with integral coordinate
lifts defines an actual embedded torus in the group. We apply this
to one further primitive commuting cocharacter.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r s : ℕ}
    {π : Action K (G.Point K) V} {b b' : Module.Basis (Fin n) K V}
    {H : Subgroup (G.Point K)} {T : G.Torus r}

namespace MatrixModel
variable (M : MatrixModel π b)
include M

theorem realize (b' : Module.Basis (Fin n) K V) (f : TorusPoints K s →* TorusPoints K n)
    (hf : ∀ v, f v ∈ diagonalGroup π b' H)
    (hp : ∀ a : Lattice n, ∃ d : Lattice s, ∀ v, character a (f v) = character d v)
    (hi : ∀ i : Fin s, ∃ a : Lattice n, ∀ v, character a (f v) = v i) :
    ∃ S : G.Torus s, S.τ.range ≤ H ∧ ∀ v, π (S.τ v) = diagonal b' (f v) := by
  classical
  choose τ hτ he using (show ∀ v, ∃ g ∈ H, π g = diagonal b' (f v) from hf)
  let ψ : TorusPoints K s →* G.Point K :=
    { toFun := τ
      map_one' := M.injective (by rw [he,map_one,map_one,map_one])
      map_mul' u v := M.injective (by rw [he,map_mul,map_mul,map_mul,he,he]) }
  have reg : LaurentFamily ψ := by
    intro a
    obtain ⟨S,c,h⟩ := M.diagonal_expansion b' a
    choose d hd using hp
    refine ⟨S.image d,?_⟩
    apply band_expansion (S := S.image d) (f := fun v => (ψ v).eval a)
    have hh : (fun v => (ψ v).eval a) = ∑ i ∈ S, c i • mon K (d i) := by
      funext v
      change (τ v).eval a = _
      rw [h _ _ (he v),Finset.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => by rw [hd];rfl)
    rw [hh]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mon_mem
      (Finset.mem_image_of_mem d hi))
  have coord (i : Fin s) : ∃ a : A, ∀ v, (ψ v).eval a = (v i : K) := by
    obtain ⟨w,hw⟩ := hi i
    obtain ⟨a,ha⟩ := M.lift_diagonal b' w
    exact ⟨a,fun v => (ha _ _ (he v)).trans (congrArg Units.val (hw v))⟩
  refine ⟨ofCoordinates ψ reg coord,?_,he⟩
  rintro _ ⟨v,rfl⟩
  exact hτ v

end MatrixModel

namespace InBasis

variable (e : InBasis π b' T)

def extra (e : InBasis π b' T) (w : Lattice n) : TorusPoints K (r+1) →* TorusPoints K n where
  toFun v := cocharacter w (v 0) * e.t (Fin.tail v)
  map_one' := by
    rw [show Fin.tail (1 : TorusPoints K (r+1)) = (1 : TorusPoints K r) from rfl,map_one,mul_one]
    funext i
    simp [cocharacter]
  map_mul' u v := by
    rw [show Fin.tail (u*v) = Fin.tail u * Fin.tail v from rfl,map_mul,mul_mul_mul_comm]
    congr 1
    funext i
    simp only [cocharacter,Pi.mul_apply,mul_zpow]

theorem extra_apply (w : Lattice n) (v : TorusPoints K (r+1)) :
    e.extra w v = cocharacter w (v 0) * e.t (Fin.tail v) := rfl

theorem extra_character (M : MatrixModel π b) [Infinite K] (w : Lattice n) (a : Lattice n) :
    ∃ d : Lattice (r+1), ∀ v, character a (e.extra w v) = character d v := by
  obtain ⟨d,hd⟩ := M.weight e a
  refine ⟨Fin.cons (Lattice.pair a w) d,fun v => ?_⟩
  rw [extra_apply,character_mul,character_pair,hd]
  conv_rhs => rw [character,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem extra_coordinates (M : MatrixModel π b) [Infinite K]
    (l : Fin r → Lattice n) (hl : ∀ i u, character (l i) (e.t u) = u i)
    (w z : Lattice n) (hz : Lattice.pair z w = 1) (hw : ∀ i, Lattice.pair (l i) w = 0)
    (i : Fin (r+1)) : ∃ a : Lattice n, ∀ v, character a (e.extra w v) = v i := by
  have h (j : Fin r) (v : TorusPoints K (r+1)) :
      character (l j) (e.extra w v) = v j.succ := by
    rw [extra_apply,character_mul,character_pair,hw,zpow_zero,one_mul,hl]
    rfl
  cases i using Fin.cases with
  | succ j => exact ⟨l j,h j⟩
  | zero =>
    obtain ⟨d,hd⟩ := M.weight e z
    let a : Lattice n := ∑ j, d j • l j
    have ha (v : TorusPoints K (r+1)) :
        character a (e.extra w v) = character d (Fin.tail v) := by
      have eq (S : Finset (Fin r)) :
          character (∑ j ∈ S, d j • l j) (e.extra w v) =
            ∏ j ∈ S, (v j.succ) ^ (d j) := by
        induction S using Finset.induction_on with
        | empty => rw [Finset.sum_empty,character_zero,Finset.prod_empty]
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi,Finset.prod_insert hi,character_add,character_smul,h,ih]
      exact eq Finset.univ
    refine ⟨z-a,fun v => ?_⟩
    rw [sub_eq_add_neg,character_add,character_neg,ha,extra_apply,character_mul,character_pair,
      hz,zpow_one,hd,mul_inv_cancel_right]

end InBasis

end CharTwo.AffineGroup.Torus
