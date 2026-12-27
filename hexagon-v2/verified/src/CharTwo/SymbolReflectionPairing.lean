import CharTwo.SymbolCentralFrame
import CharTwo.SymbolProperHeight
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Coroot compatibility from finiteness of the normalizer action

Two reflections with a common root direction can only differ by a
transvection. A nontrivial transvection has infinite order on the
integral lattice. This proves compatibility of the coroot pairings
with opposition and with arbitrary signed root reflections.
-/
namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

theorem no_transvection [Infinite K] {u : Module.End ℤ F.P} (hu : u ∈ F.normalizerMaps)
    {x a : F.P} {k : ℤ} (h : u a = a) (e : u x = x + k • a) (ha : a ≠ 0) : k = 0 := by
  let := F.normalizer_finite
  let p (n : ℕ) : F.normalizerMaps := ⟨u^n,F.normalizerMaps.pow_mem hu n⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite p
  have hp (i : ℕ) : (u^i) x = x + ((i : ℤ)*k) • a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_add,e,map_smul,h,add_assoc,
        ← add_smul,Nat.cast_succ,add_mul,one_mul,add_comm k]
  have hh : (u^m) x = (u^n) x := congrArg (fun w : F.normalizerMaps => w.val x) he
  rw [hp,hp,add_right_inj] at hh
  have hw : (m : ℤ)*k = n*k := smul_left_injective ℤ ha hh
  exact (mul_eq_zero.mp (by rw [sub_mul,hw,sub_self] : ((m : ℤ)-n)*k = 0)).resolve_left
    (sub_ne_zero.mpr (by omega))

namespace Data
variable {d : F.Data}

/-- A signed action suffices, since conjugation of a reflection is
unchanged by a simultaneous sign on the two sides. -/
structure Symmetry (d : F.Data) where
  s : Module.End ℤ F.P
  square : ∀ x, s (s x) = x
  conjugates : ∀ a ∈ d.roots, s * d.rootReflection a * s ∈ F.normalizerMaps

namespace Symmetry
variable (v : d.Symmetry)

def neg : d.Symmetry where
  s := -v.s
  square x := by rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,v.square,neg_neg]
  conjugates a ha := by rw [neg_mul,neg_mul_neg]; exact v.conjugates a ha

theorem pair [Infinite K] {a b : F.P} (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (he : v.s a = b) (x : F.P) :
    Lattice.pair (v.s x) (d.coroot b) = Lattice.pair x (d.coroot a) := by
  let u := d.rootReflection b * (v.s * d.rootReflection a * v.s)
  have hu : u ∈ F.normalizerMaps :=
    F.normalizerMaps.mul_mem (d.reflection_normalizes b hb) (v.conjugates a ha)
  have hs : v.s b = a := by rw [← he,v.square]
  have huv : u b = b := by
    change d.rootReflection b (v.s (d.rootReflection a (v.s b))) = b
    rw [hs,d.reflection_neg a ha,map_neg,he,map_neg,d.reflection_neg b hb,neg_neg]
  have hux : u (v.s x) = v.s x +
      (Lattice.pair x (d.coroot a) - Lattice.pair (v.s x) (d.coroot b)) • b := by
    change d.rootReflection b (v.s (d.rootReflection a (v.s (v.s x)))) = _
    rw [v.square,d.reflection_apply a x,map_sub,map_smul,he,map_sub,map_smul,
      d.reflection_neg b hb,smul_neg,sub_neg_eq_add,d.reflection_apply,
      sub_smul,sub_add_eq_add_sub,add_sub_assoc]
  exact (sub_eq_zero.mp (no_transvection hu huv hux ((d.positive _).mp hb).1)).symm

end Symmetry

def reflectionSymmetry (d : F.Data) (a : F.P) (ha : a ∈ d.roots) : d.Symmetry where
  s := d.rootReflection a
  square x := DFunLike.congr_fun (d.reflection_involution _ ha) x
  conjugates _ hb := F.normalizerMaps.mul_mem
    (F.normalizerMaps.mul_mem (d.reflection_normalizes _ ha) (d.reflection_normalizes _ hb))
    (d.reflection_normalizes _ ha)

theorem longest_normalizes (d : F.Data) : d.w₀.toLinearMap ∈ F.normalizerMaps := by
  obtain ⟨n,-,h⟩ := d.longest
  exact ⟨n,h⟩

variable [Infinite K]

def Representative.symmetry (w : d.Representative) : d.Symmetry where
  s := d.w₀.toLinearMap
  square := w.involution
  conjugates _ hb := F.normalizerMaps.mul_mem
    (F.normalizerMaps.mul_mem d.longest_normalizes (d.reflection_normalizes _ hb))
    d.longest_normalizes

def Opposes (d : F.Data) : Prop := ∀ a ∈ d.roots, -d.w₀ a ∈ d.roots

namespace Opposes
variable (h : d.Opposes) (w : d.Representative)
include h w

theorem pair (i a : F.P) (ha : a ∈ d.roots) :
    Lattice.pair (-d.w₀ i) (d.coroot (-d.w₀ a)) = Lattice.pair i (d.coroot a) :=
  w.symmetry.neg.pair ha (h a ha) rfl i

theorem dominant {i : F.P} (hi : d.Dominant i) : d.Dominant (-d.w₀ i) := by
  intro a ha
  have he := h.pair w i _ (h a ha)
  rw [map_neg,w.involution,neg_neg] at he
  rw [he]
  exact hi _ (h a ha)

theorem reverses : d.Reverses := by
  intro i
  have he : d.height i = d.height (-d.w₀ i) := by
    rw [d.height_sum,d.height_sum]
    apply Finset.sum_bij (fun a _ => -d.w₀ a)
    · exact h
    · exact fun _ _ _ _ he => d.w₀.injective (neg_injective he)
    · exact fun b hb => ⟨_,h b hb,by rw [map_neg,w.involution,neg_neg]⟩
    · exact fun a ha => (h.pair w i a ha).symm
  have hn : d.height (-d.w₀ i) = -d.height (d.w₀ i) := neg_pair _ _
  exact (neg_eq_iff_eq_neg.mp (hn.symm.trans he.symm))

end Opposes
end Data
end
end CharTwo.AffineGroup.Flag
