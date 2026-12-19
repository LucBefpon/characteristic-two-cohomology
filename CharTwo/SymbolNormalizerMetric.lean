import CharTwo.SymbolOrbitLimit

/-!
# An integral form invariant under the full torus normalizer

The finite set of endomorphisms on the actual character lattice
can be used before the reflection group has been identified.
On every affine line, two distinct characters of equal norm have
opposite and nonzero pairings with their difference.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (F : G.Flag) {i a : F.P} {m n : ℕ}

local instance normalizerType : Fintype F.normalizerMaps :=
  let _ := F.normalizer_finite
  Fintype.ofFinite _

def normalPair (i a : F.P) : ℤ :=
  ∑ w : F.normalizerMaps, Lattice.pair (w.val i) (w.val a)

theorem normalPair_symm (i a : F.P) : F.normalPair i a = F.normalPair a i := by
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem normalPair_add (i a b : F.P) :
    F.normalPair (i+a) b = F.normalPair i b + F.normalPair a b := by
  simp only [normalPair,map_add,add_pair,Finset.sum_add_distrib]

theorem normalPair_neg (i a : F.P) : F.normalPair (-i) a = -F.normalPair i a := by
  simp only [normalPair,map_neg,neg_pair,Finset.sum_neg_distrib]

theorem normalPair_smul (c : ℤ) (i a : F.P) :
    F.normalPair (c • i) a = c * F.normalPair i a := by
  simp only [normalPair,map_smul,smul_pair,Finset.mul_sum]

theorem normalPair_pos (ha : a ≠ 0) : 0 < F.normalPair a a := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  apply Finset.sum_pos' (fun w _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  refine ⟨1,Finset.mem_univ _,?_⟩
  change 0 < Lattice.pair a a
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem normalPair_invariant {g : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hg : F.Implements g w.toLinearMap) (i a : F.P) :
    F.normalPair (w i) (w a) = F.normalPair i a := by
  let v : F.normalizerMaps := ⟨w.toLinearMap,g,hg⟩
  let f (u : F.normalizerMaps) := u*v
  have hi : Function.Injective f := by
    intro u t he
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    obtain ⟨x,rfl⟩ := w.surjective b
    exact congrArg (fun z : F.normalizerMaps => z.val x) he
  let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  exact Equiv.sum_comp e (fun u : F.normalizerMaps => Lattice.pair (u.val i) (u.val a))

theorem ray_equation (hm : 0 < m)
    (he : F.normalPair (ray i a m) (ray i a m) = F.normalPair i i) :
    (m : ℤ) * F.normalPair a a = -(2 * F.normalPair i a) := by
  rw [ray,F.normalPair_add,F.normalPair_smul,F.normalPair_symm i,F.normalPair_add,
    F.normalPair_smul,F.normalPair_symm a i,F.normalPair_symm a,F.normalPair_add,
    F.normalPair_smul] at he
  apply (mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0))
  calc
    _ = (F.normalPair i i + (m:ℤ)*F.normalPair i a +
        (m:ℤ)*(F.normalPair i a + (m:ℤ)*F.normalPair a a)) - F.normalPair i i -
        (m:ℤ)*(2*F.normalPair i a) := by ring
    _ = _ := by rw [he];ring

theorem ray_sign (ha : a ≠ 0) (hm : 0 < m)
    (he : F.normalPair (ray i a m) (ray i a m) = F.normalPair i i) :
    F.normalPair i a < 0 ∧ 0 < F.normalPair (ray i a m) a := by
  have hh := F.ray_equation hm he
  have hp := mul_pos (show (0 : ℤ) < m by omega) (F.normalPair_pos ha)
  rw [ray,F.normalPair_add,F.normalPair_smul]
  omega

theorem ray_unique (ha : a ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (he : F.normalPair (ray i a m) (ray i a m) = F.normalPair i i)
    (hf : F.normalPair (ray i a n) (ray i a n) = F.normalPair i i) : m = n :=
  Int.ofNat_injective (mul_right_cancel₀ (F.normalPair_pos ha).ne'
    ((F.ray_equation hm he).trans (F.ray_equation hn hf).symm))

end
end CharTwo.AffineGroup.Flag
