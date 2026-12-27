import PhaseTwo.ManuscriptLateOrthogonalSections

/-! # Theorem 12.6, symplectic elementary transformations

Long roots move two pairs of sections with coefficient t, and
the short root of B moves one pair with coefficient t².
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {z : Slot n → A} {g : G.Point K} {a b : Slot n}
open CharTwo.PhaseTwo.AC

theorem mate_ne (a : Slot n) : mate a ≠ a := by
  obtain ⟨i,_|_⟩ := a <;> simp [mate]

theorem mate_inj : Function.Injective (mate (n := n)) :=
  Function.LeftInverse.injective mate_mate

variable [CharP K 2]

theorem shear (D : Space n K → Space n K)
    (hd : ∀ x, G.regularL g (embed K z x) = embed K z (x + D x))
    (hs : ∀ x y, polar (D x) y = polar (D y) x)
    (hz : ∀ x, D (D x) = 0) : Carries z g := by
  refine ⟨fun x => x + D x,hd,fun x y => ?_⟩
  have h0 : polar 0 y = 0 := by simp [polar]
  rw [polar_add,polar_symm x,polar_add,polar_symm y,polar_symm (D x),polar_add,
    polar_symm y (D x),hs y (D x),hz,h0,add_zero,hs x y,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem paired {t : K} (hab : a ≠ b)
    (h : ∀ i, G.regularL g (z i) =
      z i + ((if i = b then t • z a else 0) +
        (if i = mate a then t • z (mate b) else 0))) : Carries z g := by
  let D : Space n K → Space n K := fun x =>
    (x b*t) • vec K a + (x (mate a)*t) • vec K (mate b)
  apply shear D
  · intro x
    rw [map_add]
    change G.regularL g (∑ i, x i • z i) = (∑ i, x i • z i) + _
    simp only [D,map_sum,map_smul,h,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_add,embed_vec,smul_smul]
  · intro x y
    simp only [D,polar_add,polar_smul,polar_vec,mate_mate]
    ring
  intro x
  have hb : D x b = 0 := by
    simp [D,vec,Ne.symm hab,Ne.symm (mate_ne b)]
  have ha : D x (mate a) = 0 := by
    simp [D,vec,mate_ne a,mate_inj.ne hab]
  change (D x b*t) • _ + (D x (mate a)*t) • _ = 0
  rw [hb,ha,zero_mul,zero_smul,zero_smul,add_zero]

theorem single {t : K}
    (h : ∀ i, G.regularL g (z i) =
      z i + (if i = mate a then t • z a else 0)) : Carries z g := by
  let D : Space n K → Space n K := fun x => (x (mate a)*t) • vec K a
  apply shear D
  · intro x
    rw [map_add]
    change G.regularL g (∑ i, x i • z i) = (∑ i, x i • z i) + _
    simp only [D,map_sum,map_smul,h,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,embed_vec,smul_smul]
  · intro x y
    simp only [D,polar_smul,polar_vec]
    ring
  intro x
  have ha : D x (mate a) = 0 := by simp [D,vec,mate_ne a]
  change (D x (mate a)*t) • vec K a = 0
  rw [ha,zero_mul,zero_smul]

end
end PhaseTwo.ManuscriptLate.Orthogonal
