import CharTwo.CascadeRank
import CharTwo.SymbolRootParameters

/-! # The reflection and involution laws from the rank-one Gauss identity -/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag}

/-- The specified element of the group acts on the specified torus
by the given integral transformation of characters. -/
def Implements (F : G.Flag) (n : G.Point K) (w : Module.End ℤ F.P) : Prop :=
  ∀ t, ∃ u, n⁻¹*F.T.τ t*n = F.T.τ u ∧ ∀ a, character (w a) t = character a u

namespace Implements
variable {g h : G.Point K} {w v : Module.End ℤ F.P}

theorem one : F.Implements 1 1 := fun t => ⟨t,by rw [inv_one,one_mul,mul_one],fun _ => rfl⟩

theorem mul (hg : F.Implements g w) (hh : F.Implements h v) : F.Implements (g*h) (w*v) := by
  intro t
  obtain ⟨u,hu,he⟩ := hg t
  obtain ⟨s,hs,hf⟩ := hh u
  refine ⟨s,?_,fun a => (he (v a)).trans (hf a)⟩
  rw [← hs,← hu,mul_inv_rev]
  simp only [mul_assoc]

theorem unique [Infinite K] (hg : F.Implements g w) (hh : F.Implements g v) : w = v := by
  apply LinearMap.ext
  intro a
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
  obtain ⟨u,hu,he⟩ := hg t
  obtain ⟨s,hs,hf⟩ := hh t
  exact ht (by rw [he,hf,F.T.injective (hu.symm.trans hs)])

end Implements

namespace Data.Root
variable {d : F.Data} {a : F.P} (p : d.Root a)

theorem gauss_one : p.minus.u 1 = p.plus.u 1 * p.n * p.plus.u 1 := by
  have hu : cocharacter (d.coroot a) (1 : Kˣ) = 1 := funext fun _ => one_zpow _
  simpa only [inv_one,Units.val_one,hu,map_one,mul_one] using p.gauss 1

theorem representative [CharP K 2] : p.n = p.plus.u 1 * p.minus.u 1 * p.plus.u 1 := by
  rw [p.gauss_one,← mul_assoc,← mul_assoc,← p.plus.add,CharTwo.add_self_eq_zero,
    p.plus.zero,one_mul,mul_assoc,← p.plus.add,CharTwo.add_self_eq_zero,p.plus.zero,mul_one]

theorem inv [CharP K 2] : p.n⁻¹ = p.n := by
  rw [p.representative,mul_inv_rev,mul_inv_rev,p.plus.involution,p.minus.involution,mul_assoc]

theorem conjugate_n (t : TorusPoints K F.rank) :
    F.T.τ t * p.n * (F.T.τ t)⁻¹ = p.n * F.T.τ (cocharacter (d.coroot a) (character a t)⁻¹) := by
  let s := character a t
  have he := congrArg (MulAut.conj (F.T.τ t)) p.gauss_one
  rw [map_mul,map_mul,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,
    p.minus.scales,p.plus.scales,character_neg,mul_one,mul_one,p.gauss,inv_inv] at he
  apply mul_left_cancel (a := p.plus.u (s : K))
  apply mul_right_cancel (b := p.plus.u (s : K))
  rw [← mul_assoc (p.plus.u (s : K)) p.n]
  exact he.symm

theorem implements : F.Implements p.n (d.rootReflection a) := by
  intro t
  refine ⟨t * (cocharacter (d.coroot a) (character a t))⁻¹,?_,fun i => ?_⟩
  · have he := p.conjugate_n t
    have hi : cocharacter (d.coroot a) (character a t)⁻¹ =
        (cocharacter (d.coroot a) (character a t))⁻¹ := funext fun _ => inv_zpow _ _
    rw [hi] at he
    have h' := congrArg (fun x => p.n⁻¹ * x * F.T.τ t) he
    simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] at h'
    rw [mul_assoc,h',← map_mul,mul_comm _ t]
  · rw [d.reflection_apply,sub_eq_add_neg,character_add,character_neg,character_smul,
      character_mul,character_inv,character_pair]

end Data.Root
end
end CharTwo.AffineGroup.Flag
