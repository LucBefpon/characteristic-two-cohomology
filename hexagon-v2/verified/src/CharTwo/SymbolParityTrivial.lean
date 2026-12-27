import CharTwo.SymbolParityDual

/-! # Triviality on reduced points and detection over dual numbers -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

variable [CharP K 2]

include K in
theorem mu_two_reduced [IsReduced R] (z : rootsOfUnity 2 R) : z = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (z.val : R) = 1
  have he : ((z.val : R) + 1)^2 = 0 := by
    rw [AffineGroup.add_sq K,(mem_rootsOfUnity' 2 z.val).mp z.property,one_pow]
    have h := congrArg (algebraMap K R) (CharTwo.add_self_eq_zero (1 : K))
    rwa [map_add,map_one,map_zero] at h
  have hz := IsNilpotent.eq_zero (show IsNilpotent ((z.val : R) + 1) from ⟨2,he⟩)
  exact add_right_cancel (hz.trans (by
    have h := congrArg (algebraMap K R) (CharTwo.add_self_eq_zero (1 : K))
    rw [map_add,map_one,map_zero] at h
    exact h.symm))

variable [Infinite K] (d : F.Data)

theorem zeta_reduced [IsReduced R] (z : rootsOfUnity 2 R) : d.zeta R z = 1 := by
  rw [mu_two_reduced (K := K) z,map_one]

omit [CharP K 2] in
theorem zeta_trivial (hh : ∀ a : F.P, Even (d.height a)) (z : rootsOfUnity 2 R) :
    d.zeta R z = 1 := by
  have ht : d.zetaTorus R z = 1 := by
    apply F.T.chartOn_injective
    rw [map_one]
    funext i
    apply Units.ext
    exact d.zeta_even z (hh (Torus.chartIndex i))
  change (Hull.incl F.T.τ.range).point (d.zetaTorus R z) = _
  rw [ht,map_one]

theorem zeta_sign_iff :
    d.zeta (Symbol.Jets.Trunc K 2) (Parity.sign K) = 1 ↔ ∀ a : F.P, Even (d.height a) := by
  refine ⟨fun h a => ?_,fun hh => d.zeta_trivial hh _⟩
  have he : d.zetaTorus (Symbol.Jets.Trunc K 2) (Parity.sign K) = 1 := by
    apply Hull.point_inj F.T.τ.range
    rw [map_one]
    exact h
  have ha : (Parity.sign K).val ^ d.height a = (Parity.sign K).val ^ (0 : ℤ) := by
    rw [zpow_zero]
    apply Units.ext
    rw [← d.zetaTorus_eval,he,(F.T.characterCoord_groupLike a).eval_one]
    rfl
  have hm := (Parity.sign_detects K).mp ha
  rw [Int.even_iff]
  exact hm

theorem zeta_trivial_iff :
    (∀ (R : Type) [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R), d.zeta R z = 1) ↔
      ∀ a : F.P, Even (d.height a) :=
  ⟨fun h => d.zeta_sign_iff.mp (h _ _),fun h _ _ _ => d.zeta_trivial h⟩

end CharTwo.AffineGroup.Flag.Data
