import PhaseTwo.ManuscriptLateSpNatural

/-! # Proposition 12.1, polynomial paths on the symplectic group

Successive transvections carry the standard basis to the columns of
any symplectic matrix. Keep the linear parameter of each transvection
to obtain a polynomial path from the identity.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Orthogonal Polynomial

def Joined (g : Mat n K) : Prop :=
  ∃ p : Mat n (Polynomial K), Mat.map n (evalRingHom 0) p = 1 ∧ Mat.map n (evalRingHom 1) p = g

theorem joined_one : Joined (1 : Mat n K) := ⟨1,map_one _,map_one _⟩

theorem Joined.mul {g h : Mat n K} (hg : Joined g) (hh : Joined h) : Joined (g*h) := by
  obtain ⟨p,hp,hp'⟩ := hg
  obtain ⟨q,hq,hq'⟩ := hh
  exact ⟨p*q,by rw [map_mul,hp,hq,one_mul],by rw [map_mul,hp',hq']⟩

variable [CharP K 2]

theorem joined_shift (v : Space n K) (t : K) : Joined (shift v t) := by
  let p := shift (C ∘ v) (X * C t)
  have he (s : K) (a : Slot n) :
      act (Mat.map n (evalRingHom s) p) (vec K a) =
        vec K a + (polar v (vec K a)*(s*t)) • v := by
    rw [act_vec]
    funext b
    change eval s (column p.val a b) = _
    rw [← act_vec]
    unfold p
    rw [act_shift]
    rw [polar_symm,polar_vec,polar_symm v,polar_vec]
    simp [vec,Pi.single_apply,apply_ite,mul_comm t s]
  refine ⟨p,act_ext (fun a => ?_),act_ext (fun a => ?_)⟩
  · rw [he,act_one,zero_mul,mul_zero,zero_smul,add_zero]
  rw [he,act_shift,one_mul]

theorem joined_trans (v : Space n K) (t : K) : ∃ g, Joined g ∧ ∀ x, act g x = trans v t x :=
  ⟨_,joined_shift v t,act_shift v t⟩

variable {Y : Slot n → Space n K} {s : Finset (Slot n)} {v w : Space n K}

theorem joined_pair (hp : polar v w ≠ 0)
    (he : ∀ i ∈ s, polar v (Y i) = polar w (Y i)) :
    ∃ g, Joined g ∧ act g v = w ∧ ∀ i ∈ s, act g (Y i) = Y i := by
  obtain ⟨g,hj,hg⟩ := joined_trans (v+w) (polar v w)⁻¹
  refine ⟨g,hj,?_,fun i hi => ?_⟩
  · rw [hg,trans,polar_add,polar_self,zero_add,polar_symm w,mul_inv_cancel₀ hp,
      one_smul,← add_assoc,twice K,zero_add]
  rw [hg,trans,polar_add,he i hi,CharTwo.add_self_eq_zero,zero_mul,zero_smul,add_zero]

theorem joined_any
    (he : ∀ i ∈ s, polar v (Y i) = polar w (Y i))
    {u z : Space n K} (hu : polar u v = 1) (hz : polar z w = 1)
    (hu' : ∀ i ∈ s, polar u (Y i) = 0) (hz' : ∀ i ∈ s, polar z (Y i) = 0) :
    ∃ g, Joined g ∧ act g v = w ∧ ∀ i ∈ s, act g (Y i) = Y i := by
  by_cases h' : polar v w = 0
  swap
  · exact joined_pair h' he
  have ha : ∃ a, polar a v ≠ 0 ∧ polar a w ≠ 0 ∧ ∀ i ∈ s, polar a (Y i) = 0 := by
    by_cases hw : polar u w = 0
    swap
    · exact ⟨u,by rw [hu]; exact one_ne_zero,hw,hu'⟩
    by_cases hv : polar z v = 0
    swap
    · exact ⟨z,hv,by rw [hz]; exact one_ne_zero,hz'⟩
    exact ⟨u+z,by rw [polar_add,hu,hv,add_zero]; exact one_ne_zero,
      by rw [polar_add,hw,hz,zero_add]; exact one_ne_zero,
      fun i hi => by rw [polar_add,hu' _ hi,hz' _ hi,add_zero]⟩
  obtain ⟨a,hv,hw,h₀⟩ := ha
  have h₁ : polar v (v+a) ≠ 0 := by rw [polar_symm,polar_add,polar_self,zero_add]; exact hv
  have h₂ : polar (v+a) w ≠ 0 := by rw [polar_add,h',zero_add]; exact hw
  obtain ⟨g,hj,hg,hg'⟩ := joined_pair (Y := Y) (s := s) h₁ fun i hi => by rw [polar_add,h₀ _ hi,add_zero]
  obtain ⟨k,hk0,hk,hk'⟩ := joined_pair (Y := Y) (s := s) h₂ fun i hi => by rw [polar_add,h₀ _ hi,add_zero,he _ hi]
  exact ⟨k*g,hk0.mul hj,by rw [act_mul,hg,hk],fun i hi => by rw [act_mul,hg' i hi,hk' i hi]⟩

theorem joined_basis
    (hY : ∀ a b, polar (Y a) (Y b) = polar (vec K a) (vec K b)) :
    ∃ g, Joined g ∧ ∀ i, act g (vec K i) = Y i := by
  suffices ∀ s : Finset (Slot n), ∃ g, Joined g ∧ ∀ i ∈ s, act g (vec K i) = Y i by
    obtain ⟨g,hj,hg⟩ := this Finset.univ
    exact ⟨g,hj,fun i => hg i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,joined_one,by simp⟩
  | insert a s ha ih =>
    obtain ⟨g,hj,hg⟩ := ih
    have hh (i) (hi : i ∈ s) : polar (act g (vec K a)) (Y i) = polar (Y a) (Y i) := by
      rw [hY,← hg i hi,act_symp]
    have hm : polar (vec K (mate a)) (vec K a) = 1 := by rw [polar_vec,mate_mate]; simp [vec]
    have hn' (i) (hi : i ∈ s) : polar (vec K (mate a)) (vec K i) = 0 := by
      rw [polar_vec,mate_mate]
      exact Pi.single_eq_of_ne (show a ≠ i from fun h => ha (h.symm ▸ hi)) _
    obtain ⟨k,hk0,hk,hk'⟩ := joined_any hh
      ((act_symp g (vec K (mate a)) _).trans hm) ((hY (mate a) a).trans hm)
      (fun i hi => by rw [← hg i hi,act_symp,hn' i hi])
      (fun i hi => by rw [hY,hn' i hi])
    refine ⟨k*g,hk0.mul hj,fun i hi => ?_⟩
    rw [act_mul]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hk
    rw [hg i hi,hk' i hi]

theorem joined (g : Mat n K) : Joined g := by
  obtain ⟨a,hj,ha⟩ := joined_basis ((polar_matrix g.val).mp g.property)
  have he : a = g := act_ext fun i => by rw [ha,act_vec]
  exact he ▸ hj

end
end PhaseTwo.ManuscriptLate.Sp
