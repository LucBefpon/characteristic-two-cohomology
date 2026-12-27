import PhaseTwo.ManuscriptSteinbergRank
import CharTwo.LocalTorusLowest
import CharTwo.SymbolSchemeOpposite

/-! # Choosing an extreme weight on a closed projective orbit -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

theorem refine_order (S : Finset (Lattice r)) (η : Lattice r) :
    ∃ v : Lattice r, Set.InjOn (fun i => Lattice.pair i v) (S : Set (Lattice r)) ∧
      ∀ i ∈ S, ∀ j ∈ S, Lattice.pair i η < Lattice.pair j η → Lattice.pair j v < Lattice.pair i v := by
  obtain ⟨u,hu⟩ := Lattice.separates S
  let N := (∑ i ∈ S, |Lattice.pair i u|) * 2 + 1
  have hn : 0 < N := by dsimp only [N]; positivity
  let v := u + (-N) • η
  have rev (i) (hi : i ∈ S) (j) (hj : j ∈ S) (h : Lattice.pair i η < Lattice.pair j η) :
      Lattice.pair j v < Lattice.pair i v := by
    have bounds (a) (ha : a ∈ S) := Finset.single_le_sum
      (f := fun l => |Lattice.pair l u|) (fun k _ => abs_nonneg _) ha
    have hi' := (abs_le.mp (bounds i hi)).1
    have hj' := (abs_le.mp (bounds j hj)).2
    have hd := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) hn.le
    rw [mul_add,mul_one] at hd
    dsimp only [v]
    rw [pair_add,pair_add,local_pair_scale,local_pair_scale,neg_mul,neg_mul]
    unfold N at *
    omega
  refine ⟨v,?_,rev⟩
  intro i hi j hj he
  change Lattice.pair i v = Lattice.pair j v at he
  rcases lt_trichotomy (Lattice.pair i η) (Lattice.pair j η) with h|h|h
  · exact ((rev i hi j hj h).ne he.symm).elim
  · dsimp only [v] at he
    rw [pair_add,pair_add,local_pair_scale,local_pair_scale,h] at he
    exact hu hi hj (add_right_cancel he)
  exact ((rev j hj i hi h).ne he).elim

variable [Infinite K]

theorem extreme [Module.Finite K M] (s : T.testWeights.Split π)
    (c : Cone π D) (η : Lattice r) :
    ∃ x ∈ D, x ≠ 0 ∧ ∃ i, x ∈ T.testWeights.eig π i ∧
      ∀ y ∈ D, ∀ j, s.proj j y ≠ 0 → Lattice.pair j η ≤ Lattice.pair i η := by
  obtain ⟨S,hS⟩ := T.indices_finite s
  obtain ⟨v,hv,hr⟩ := refine_order S η
  let R := S.filter fun j => ∃ y ∈ D, s.proj j y ≠ 0
  have hm (j) : j ∈ R ↔ ∃ y ∈ D, s.proj j y ≠ 0 := Finset.mem_filter.trans
    ⟨And.right,fun h => ⟨by obtain ⟨y,_,hy⟩ := h; exact hS j y hy,h⟩⟩
  obtain ⟨y,hy,hn⟩ := c.nonempty
  obtain ⟨j,hj⟩ := s.exists_proj hn
  obtain ⟨i,hi,hl⟩ := R.exists_min_image (fun j => Lattice.pair j v) ⟨j,(hm j).mpr ⟨y,hy,hj⟩⟩
  obtain ⟨x,hx,hi⟩ := (hm i).mp hi
  have ho : T.Orders s v := fun a b x y h k => hv (hS a x h) (hS b y k)
  have hf : T.Floor s v x i := fun k hk => by_contra fun h =>
    hk.not_ge (hl k ((hm k).mpr ⟨x,hx,h⟩))
  refine ⟨s.proj i x,?_,hi,i,s.weight_proj i x,fun z hz k hk => le_of_not_gt fun h =>
    (hr i (hS i x hi) k (hS k z hk) h).not_ge (hl k ((hm k).mpr ⟨z,hz,hk⟩))⟩
  apply c.closed
  intro f hf'
  apply mem_vanish.mp ((T.lowest_limit s ho hi hf).vanish_le ?_) _ (mem_orbit π _)
  apply mem_vanish.mpr
  rintro _ ⟨g,a,rfl⟩
  exact mem_vanish.mp hf' _ (c.stable g a x hx)


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
