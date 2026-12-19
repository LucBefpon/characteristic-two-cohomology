import CharTwo.VertexRightFields

/-!
# Parity of the sum of the positive roots on each coroot

Pair positive roots by reflection followed by orientation. Off the
diagonal the two values agree in characteristic two. The only fixed
roots with nonzero integral pairing are the reflecting roots themselves.
This does not require the weight ρ to be a character.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}

abbrev rootSum (d : F.Data) : F.P := ∑ c ∈ d.roots, c

theorem NoDouble.reflection_axis (h : d.NoDouble) (hp : d.PositiveHeights)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (he : -d.rootReflection a b = b) : a = b := by
  let m := Lattice.pair b (d.coroot a)
  have he₁ : (2:ℤ) • b = m • a := by
    rw [d.reflection_apply,neg_sub,sub_eq_iff_eq_add] at he
    rw [two_smul]
    exact he.symm
  have hh := congrArg (fun z => Lattice.pair z d.twiceRho) he₁
  rw [smul_pair,smul_pair] at hh
  change 2 * d.height b = m * d.height a at hh
  have ht : d.height a • b = d.height b • a := by
    apply smul_right_injective F.P (by decide : (2:ℤ) ≠ 0)
    dsimp only
    rw [smul_comm,he₁,smul_smul,smul_smul,mul_comm (d.height a),← hh]
  rcases le_total (d.height a) (d.height b) with hle|hle
  · exact h.ray hp ha hb hle ht
  exact (h.ray hp hb ha hle ht.symm).symm

variable [CharP K 2]

theorem Signed.sum_even (s : d.Signed) (h : d.NoDouble) (hp : d.PositiveHeights)
    (ha : a ∈ d.roots) : (Lattice.pair d.rootSum (d.coroot a) : K) = 0 := by
  rw [rootSum,sum_pair,Int.cast_sum]
  have hr (b : F.P) : Lattice.pair (d.rootReflection a b) (d.coroot a) =
      -Lattice.pair b (d.coroot a) := by
    rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ ha).1]
    omega
  apply Finset.sum_involution (fun b _ => d.orient a b) _ _
    (fun _ hb => s.orient_mem ha hb) (fun _ hb => s.orient_twice ha hb)
  · intro b _
    unfold orient
    split
    · rw [hr,Int.cast_neg,add_neg_cancel]
    rw [neg_pair,hr,neg_neg,CharTwo.add_self_eq_zero]
  intro b hb hn he
  unfold orient at he
  split at he
  · have hz := hr b
    rw [he] at hz
    exact hn (by rw [show Lattice.pair b (d.coroot a) = 0 by omega,Int.cast_zero])
  have hba := h.reflection_axis hp ha hb he
  subst b
  exact hn (by rw [(d.reflection _ ha).1,Int.cast_ofNat,CharTwo.two_eq_zero])

theorem Signed.tangent_zero [Infinite K] (s : d.Signed) (h : d.NoDouble)
    (ha : a ∈ d.roots) (p : d.Root a) :
    F.T.dChar (-d.rootSum) p.corootTangent = 0 := by
  rw [p.coroot_pair,neg_pair,Int.cast_neg,s.sum_even h s.positive ha,neg_zero]

end CharTwo.AffineGroup.Flag.Data
