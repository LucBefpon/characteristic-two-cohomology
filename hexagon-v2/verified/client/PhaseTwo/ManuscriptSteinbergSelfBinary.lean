import PhaseTwo.ManuscriptPicardLineSolvable

/-! # Aligning elements of 2-power order when commutators have odd order -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

open scoped commutatorElement

variable {D : Type} [Group D]

/-- A commutator of odd order has a fourth root in its cyclic subgroup. -/
theorem fourth {x : D} {n : ℕ} (hn : Odd n) (hx : x^n = 1) :
    ∃ k : ℕ, (x^k)^4 = x := by
  obtain ⟨k,rfl⟩ := hn
  refine ⟨(k+1)*(k+1),?_⟩
  have hs : (x^(k+1))^2 = x := by
    rw [← pow_mul,show (k+1)*2 = (2*k+1)+1 by omega,pow_succ,hx,one_mul]
  rw [pow_mul,show (4:ℕ) = 2*2 from rfl,pow_mul,← pow_mul (x^(k+1)),
    Nat.mul_comm (k+1) 2,pow_mul,hs,hs]

theorem adjusts_squares {a b : D} (ha : Commute (a^2) b) (hb : Commute a (b^2))
    {n : ℕ} (hn : Odd n) (hx : ⁅a,b⁆^n = 1) :
    ∃ k : ℕ, Commute ((⁅a,b⁆^k)⁻¹*a*⁅a,b⁆^k) b := by
  let x := ⁅a,b⁆
  have ax : a*x*a⁻¹ = x⁻¹ := by
    dsimp only [x]
    rw [commutatorElement_def]
    calc
      _ = a^2 * b * a⁻¹ * b⁻¹ * a⁻¹ := by rw [pow_two]; group
      _ = _ := by rw [ha.eq]; group
  have bx : b*x*b⁻¹ = x⁻¹ := by
    dsimp only [x]
    rw [commutatorElement_def]
    calc
      _ = b * a * b * a⁻¹ * (b^2)⁻¹ := by group
      _ = _ := by rw [mul_assoc,hb.inv_inv.eq]; group
  obtain ⟨k,hk⟩ := fourth hn hx
  let c := x^k
  have ac : a*c*a⁻¹ = c⁻¹ := by rw [show c = x^k from rfl,← conj_pow,ax,inv_pow]
  have bc : b*c*b⁻¹ = c⁻¹ := by rw [show c = x^k from rfl,← conj_pow,bx,inv_pow]
  have ab : a*b = c^4*(b*a) := by
    rw [show c^4 = ⁅a,b⁆ from hk,commutatorElement_def]
    group
  refine ⟨k,?_⟩
  change c⁻¹*a*c*b = b*(c⁻¹*a*c)
  have he : c⁻¹*a*c = (c⁻¹)^2*a := by
    rw [pow_two]
    calc
      _ = c⁻¹*(a*c*a⁻¹)*a := by group
      _ = _ := by rw [ac]
  rw [he,mul_assoc,ab]
  calc
    _ = c^2*(b*a) := by group
    _ = _ := by
      have h' : b*c⁻¹*b⁻¹ = c := by
        calc
          _ = (b*c*b⁻¹)⁻¹ := by group
          _ = _ := by rw [bc,inv_inv]
      have he' : b*(c⁻¹)^2*b⁻¹ = c^2 := by rw [← conj_pow,h']
      rw [← he']
      group

theorem conj_pow' {g a : D} {n : ℕ} : (g⁻¹*a*g)^n = g⁻¹*a^n*g := by
  simpa only [inv_inv] using (conj_pow (i := n) (a := g⁻¹) (b := a))

/-- In a group in which all commutators have odd order, two elements
of 2-power order can be made to commute by conjugating the first. -/
theorem align (m n : ℕ) (H : Subgroup D)
    (hc : ∀ x ∈ H, ∀ y ∈ H, ∃ d : ℕ, Odd d ∧ ⁅x,y⁆^d = 1)
    (a b : D) (ha : a ∈ H) (hb : b ∈ H)
    (hm : a^(2^m : ℕ) = 1) (hn : b^(2^n : ℕ) = 1) :
    ∃ g ∈ H, Commute (g⁻¹*a*g) b := by
  induction m generalizing H n a b with
  | zero =>
    rw [pow_zero,pow_one] at hm
    exact ⟨1,H.one_mem,by rw [hm,inv_one,mul_one,mul_one]; exact Commute.one_left _⟩
  | succ m ih =>
    induction n generalizing H a b with
    | zero =>
      rw [pow_zero,pow_one] at hn
      exact ⟨1,H.one_mem,by rw [hn]; exact Commute.one_right _⟩
    | succ n ih' =>
      have ha2 : (a^2)^(2^m : ℕ) = 1 := by rw [← pow_mul,← pow_succ',hm]
      obtain ⟨g,hg,hg'⟩ := ih (n+1) H hc (a^2) b (H.pow_mem ha 2) hb ha2 hn
      let z := g⁻¹*a*g
      have hz : z ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hg) ha) hg
      have hzc : Commute (z^2) b := by
        rw [show z = g⁻¹*a*g from rfl,conj_pow']
        exact hg'
      let J := H ⊓ Subgroup.centralizer {z^2}
      have hj (x : D) (hx : x ∈ H) (hc : Commute (z^2) x) : x ∈ J := by
        refine ⟨hx,Subgroup.mem_centralizer_iff.mpr ?_⟩
        rintro _ rfl
        exact hc
      have hjz := hj z hz ((Commute.refl z).pow_left 2)
      have hjb := hj b hb hzc
      have hz' : z^(2^(m+1) : ℕ) = 1 := by
        rw [show z = g⁻¹*a*g from rfl,conj_pow',hm,mul_one,inv_mul_cancel]
      have hb2 : (b^2)^(2^n : ℕ) = 1 := by rw [← pow_mul,← pow_succ',hn]
      obtain ⟨k,hk,hk'⟩ := ih' J (fun x hx y hy => hc x hx.1 y hy.1) z (b^2)
        hjz (J.pow_mem hjb 2) hz' hb2
      let u := k⁻¹*z*k
      have hu : u ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hk.1) hz) hk.1
      have hu' : Commute (u^2) b := by
        rw [show u = k⁻¹*z*k from rfl,conj_pow',mul_assoc,
          Subgroup.mem_centralizer_iff.mp hk.2 _ (Set.mem_singleton _),inv_mul_cancel_left]
        exact hzc
      obtain ⟨d,hd,hx⟩ := hc u hu b hb
      obtain ⟨i,hi⟩ := adjusts_squares hu' hk' hd hx
      have he : ⁅u,b⁆ ∈ H := by
        rw [commutatorElement_def]
        exact H.mul_mem (H.mul_mem (H.mul_mem hu hb) (H.inv_mem hu)) (H.inv_mem hb)
      refine ⟨g*k*⁅u,b⁆^i,H.mul_mem (H.mul_mem hg hk.1) (H.pow_mem he _),?_⟩
      simpa only [u,z,mul_inv_rev,mul_assoc] using hi

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
