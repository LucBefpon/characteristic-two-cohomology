import CharTwo.SymbolReflectionPairing

/-!
# Uniqueness of the coroot of a fixed root

The normalizer condition on torus points determines the entire integral
cocharacter. The proof works even if the root or coroot is divisible in
the integral lattice.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {a : F.P} {y z : F.Y}

private def mirror (a : F.P) (y : F.Y) : Module.End ℤ F.P where
  toFun x := x - Lattice.pair x y • a
  map_add' x v := by rw [add_pair,add_smul,add_sub_add_comm]
  map_smul' n x := by rw [smul_pair,mul_smul,smul_sub]; rfl

private theorem mirror_apply (x : F.P) :
    mirror a y x = x - Lattice.pair x y • a := rfl

private theorem Coroot.opposite (h : F.Coroot a y) : mirror a y a = -a := by
  rw [mirror_apply,h.1,show (2 : ℤ) = 1+1 from rfl,add_smul,one_smul,
    sub_add_eq_sub_sub,sub_self,zero_sub]

private theorem Coroot.normalizes (h : F.Coroot a y) : mirror a y ∈ F.normalizerMaps := by
  obtain ⟨n,hn⟩ := h.2
  refine ⟨n,fun t => ⟨_,hn t,fun i => ?_⟩⟩
  rw [mirror_apply,sub_eq_add_neg,character_add,character_neg,character_smul,
    character_mul,character_inv,character_pair]

private theorem coordinate (i : Fin F.rank) (v : F.Y) :
    Lattice.pair (unitVector i) v = v i := by
  unfold Lattice.pair unitVector
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem Coroot.unique [Infinite K] (h : F.Coroot a y) (h' : F.Coroot a z) : y = z := by
  have hne : a ≠ 0 := by
    intro hz
    have he := h.1
    rw [hz,zero_pair] at he
    contradiction
  let u := mirror a z * mirror a y
  have hu : u ∈ F.normalizerMaps := F.normalizerMaps.mul_mem h'.normalizes h.normalizes
  have ha : u a = a := by
    change mirror a z (mirror a y a) = a
    rw [h.opposite,map_neg,h'.opposite,neg_neg]
  have he (x : F.P) :
      u x = x + (Lattice.pair x y - Lattice.pair x z) • a := by
    change mirror a z (mirror a y x) = _
    rw [mirror_apply (y := y),map_sub,map_smul,h'.opposite,smul_neg,sub_neg_eq_add,
      mirror_apply,sub_smul,sub_add_eq_add_sub,add_sub_assoc]
  funext i
  have eq := sub_eq_zero.mp (no_transvection hu ha (he (unitVector i)) hne)
  rw [coordinate,coordinate] at eq
  exact eq

namespace Data
variable (d e : F.Data)

theorem roots_eq : d.roots = e.roots :=
  Finset.ext fun b => (d.positive b).trans (e.positive b).symm

theorem coroot_eq [Infinite K] (ha : a ∈ d.roots) : d.coroot a = e.coroot a :=
  (d.reflection a ha).unique (e.reflection a (d.roots_eq e ▸ ha))

end Data
end
end CharTwo.AffineGroup.Flag
