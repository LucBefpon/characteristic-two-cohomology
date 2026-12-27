import CharTwo.LocalLong

/-!
# The seven possible grades of a dominant root

The proof uses a finite invariant metric. A different positive root of
grade two or three pairs back with coefficient one. This makes the
rank-one identity effective without appealing to a classification of
root systems.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}

structure DominantRoot (d : F.Data) (a : F.P) : Prop where
  support : d.RootSupport
  reduced : d.NoDouble
  root : a ∈ d.roots
  dominant : d.Dominant a

namespace DominantRoot
variable (g : d.DominantRoot a)
include g

theorem two : Lattice.pair a (d.coroot a) = 2 := (d.reflection _ g.root).1

theorem ne : a ≠ 0 := ((d.positive _).mp g.root).1

variable [Infinite K]

theorem nonneg (hb : b ∈ d.roots) : 0 ≤ Lattice.pair b (d.coroot a) := by
  by_cases he : Lattice.pair a (d.coroot b) = 0
  · rw [(d.pair_zero_iff hb g.root).mpr he]
  exact ((d.pair_positive_iff hb g.root).mpr
    (lt_of_le_of_ne (g.dominant _ hb) (Ne.symm he))).le

theorem reciprocal (hb : b ∈ d.roots) (hn : b ≠ a)
    (hp : 2 ≤ Lattice.pair b (d.coroot a)) : Lattice.pair a (d.coroot b) = 1 := by
  have hh := (d.pair_positive_iff hb g.root).mp (by omega)
  by_contra he
  have h₁ := d.metric_pair g.root b
  have h₂ := d.metric_pair hb a
  have ha := d.metric_nonneg a
  have hb' := d.metric_nonneg b
  have hka := mul_le_mul_of_nonneg_right hp ha
  have hkb := mul_le_mul_of_nonneg_right (show 2 ≤ Lattice.pair a (d.coroot b) by omega) hb'
  have hd := d.metric_pos (sub_ne_zero.mpr hn)
  rw [metric_sub,d.metric_symm b (b-a),metric_sub,d.metric_symm a (b-a),metric_sub] at hd
  omega

theorem three (hb : b ∈ d.roots) : Lattice.pair b (d.coroot a) ≤ 3 := by
  by_contra! hp
  have hne : b ≠ a := fun he => by rw [he,g.two] at hp;omega
  have hh := d.metric_pair hb a
  rw [g.reciprocal hb hne (by omega),one_mul] at hh
  have ha := d.metric_nonneg a
  have h₀ := mul_le_mul_of_nonneg_right (show 4 ≤ Lattice.pair b (d.coroot a) by omega) ha
  rw [d.metric_pair g.root,d.metric_symm b a] at h₀
  have hn : b ≠ (2:ℤ) • a := by
    intro he
    rw [he,show (2:ℤ) = 1+1 from rfl,add_smul,one_smul] at hb
    exact g.reduced _ g.root hb
  have hd := d.metric_pos (sub_ne_zero.mpr hn)
  rw [metric_sub,d.metric_symm b (b-_),metric_sub,metric_smul,
    d.metric_smul,d.metric_symm a (b-_),metric_sub,metric_smul,d.metric_symm b a] at hd
  omega

theorem bounds {v : G.lie} (hv : F.T.Weight b v) (hn : v ≠ 0) :
    -3 ≤ Lattice.pair b (d.coroot a) ∧ Lattice.pair b (d.coroot a) ≤ 3 := by
  by_cases hz : b = 0
  · rw [hz,zero_pair]
    exact ⟨by decide,by decide⟩
  rcases g.support _ hz _ hn hv with h|h
  · exact ⟨(show (-3:ℤ) ≤ 0 by decide).trans (g.nonneg h),g.three h⟩
  have hl := g.nonneg h
  have hu := g.three h
  rw [neg_pair] at hl hu
  omega

theorem outside {v : G.lie} (hv : F.T.Weight b v)
    (h : Lattice.pair b (d.coroot a) < -3 ∨ 3 < Lattice.pair b (d.coroot a)) : v = 0 := by
  by_contra hn
  have := g.bounds hv hn
  omega

theorem pos_weight {v : G.lie} (hv : F.T.Weight b v) (hn : v ≠ 0)
    (hp : 0 < Lattice.pair b (d.coroot a)) : b ∈ d.roots := by
  have hz : b ≠ 0 := fun e => by rw [e,zero_pair] at hp;omega
  refine (g.support _ hz _ hn hv).resolve_right (fun he => ?_)
  have := g.nonneg he
  rw [neg_pair] at this
  omega

theorem pos_signed (hs : b ∈ d.roots ∨ -b ∈ d.roots)
    (hp : 0 < Lattice.pair b (d.coroot a)) : b ∈ d.roots := by
  refine hs.resolve_right (fun he => ?_)
  have := g.nonneg he
  rw [neg_pair] at this
  omega

theorem reflect_positive (hb : b ∈ d.roots) (hp : 0 < Lattice.pair b (d.coroot a)) :
    -d.rootReflection a b ∈ d.roots := by
  apply g.pos_signed ((g.support.signed a g.root b hb).symm.imp_right (by rw [neg_neg];exact id))
  rw [neg_pair,d.reflection_apply,sub_pair,smul_pair,g.two]
  omega

theorem opposite (hb : b ∈ d.roots) (hp : Lattice.pair b (d.coroot a) = 1) :
    a-b ∈ d.roots := by
  have he := g.reflect_positive hb (by omega)
  rwa [d.reflection_apply,hp,one_smul,neg_sub] at he

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
