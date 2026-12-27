import PhaseTwo.ManuscriptOrbitFirstOrder
import CharTwo.LocalSmoothGroup

/-!
# The factorization in Proposition 8.7 over arbitrary test rings

After lifting the reduction into the smooth subgroup, the displacement
lies in a finitely generated ideal consisting of elements of square zero.
Successive corrections eliminate it modulo the square of the current
ideal. Finite generation of the group coordinate algebra gives termination
even over non-Noetherian test rings.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.Geometric CharTwo.Stabilizer

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}
    {I : Ideal R} {U V W : G.SubgroupEquations} {x : G.Point R}

variable [CharP K 2] [Algebra.FiniteType K A]

theorem near_factor (hv : U.ideal ≤ V.ideal) (hw : U.ideal ≤ W.ideal)
    (ht : tangent U ≤ tangent V ⊔ tangent W)
    (hs : ∀ r ∈ I, r^2 = 0) (m : ℕ) (hm : I^(2^m : ℕ) = ⊥)
    (hx : reduce I x = 1) (hu : x ∈ U.points R) :
    ∃ y ∈ V.points R, ∃ z ∈ W.points R, y*z = x := by
  induction m generalizing I x with
  | zero =>
    rw [pow_zero,pow_one] at hm
    subst I
    exact ⟨1,(V.points R).one_mem,1,(W.points R).one_mem,by
      rw [one_mul,reduce_bot (hx.trans (map_one _).symm)]⟩
  | succ m ih =>
    obtain ⟨y,hy,z,hz,he⟩ := first_order hs ht hx hu
    have h : reduce (I^2) (y⁻¹*x*z⁻¹) = 1 := by
      rw [map_mul,map_mul,map_inv,map_inv,he,map_mul,inv_mul_cancel_left,mul_inv_cancel]
    have h' : y⁻¹*x*z⁻¹ ∈ U.points R := (U.points R).mul_mem
      ((U.points R).mul_mem ((U.points R).inv_mem (points_le hv hy)) hu)
      ((U.points R).inv_mem (points_le hw hz))
    rw [pow_succ',pow_mul] at hm
    obtain ⟨y',hy',z',hz',he'⟩ := ih (fun _ ha =>
      hs _ (Ideal.pow_le_self (by decide : 2 ≠ 0) ha)) hm h h'
    refine ⟨y*y',(V.points R).mul_mem hy hy',z'*z,(W.points R).mul_mem hz' hz,?_⟩
    rw [mul_assoc,← mul_assoc y',he']
    group

theorem nil_ideal (h : ∀ a ∈ Hull.ideal H, a^2 ∈ U.ideal) (hu : x ∈ U.points R) :
    let I := (Hull.ideal H).map x.eval.toRingHom
    (∀ r ∈ I, r^2 = 0) ∧ (∃ m : ℕ, I^(2^m : ℕ) = ⊥) ∧ reduce I x ∈ (closed H).points _ := by
  intro I
  let := Algebra.FiniteType.isNoetherianRing K A
  have hs : ∀ r ∈ I, r^2 = 0 := by
    intro r hr
    change r ∈ Submodule.span R (x.eval.toRingHom '' (Hull.ideal H : Set A)) at hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a,ha,rfl⟩ := hr
      rw [← map_pow]
      exact (U.test _ _).mp hu (h a ha)
    | zero => rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    | add r s _ _ hr hs => rw [AffineGroup.add_sq K,hr,hs,add_zero]
    | smul r s _ hs => rw [smul_eq_mul,mul_pow,hs,mul_zero]
  have hf : I.FG := Ideal.FG.map (Ideal.fg_of_isNoetherianRing _) _
  have hn : I ≤ (⊥ : Ideal R).radical := fun r hr => ⟨2,Ideal.mem_bot.mpr (hs r hr)⟩
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hn hf
  refine ⟨hs,⟨m,bot_unique ((Ideal.pow_le_pow_right
    (Nat.lt_two_pow_self (n := m)).le).trans hm)⟩,?_⟩
  apply ((closed H).test _ _).mpr
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem x.eval.toRingHom ha)

variable [IsAlgClosed K]

theorem factor (hv : U.ideal ≤ V.ideal) (hw : U.ideal ≤ Hull.ideal H)
    (hc : G.Connected (H : Set (G.Point K)))
    (hs : ∀ a ∈ Hull.ideal H, a^2 ∈ U.ideal)
    (ht : tangent U ≤ tangent V ⊔ subgroupLie H) (hu : x ∈ U.points R) :
    ∃ y ∈ V.points R, ∃ z ∈ (closed H).points R, y*z = x := by
  let I := (Hull.ideal H).map x.eval.toRingHom
  obtain ⟨h,⟨m,hm⟩,hx⟩ := nil_ideal hs hu
  let p := Ideal.Quotient.mkₐ K I
  have hn : IsNilpotent (RingHom.ker p) := by
    rw [show RingHom.ker p = I from Ideal.Quotient.mkₐ_ker K I]
    exact ⟨2^m,hm⟩
  obtain ⟨u,he⟩ := hx
  obtain ⟨f,hf⟩ := Smooth.lift_nilpotent (G := Hull.scheme H) (Hull.smooth H hc) p
    (Ideal.Quotient.mkₐ_surjective K I) hn u.eval
  let g := (Hull.incl H).point (⟨f⟩ : (Hull.scheme H).Point R)
  have hg : g ∈ (closed H).points R := ⟨_,rfl⟩
  have he' : reduce I g = reduce I x := by
    refine Eq.trans ?_ he
    exact congrArg (Hull.incl H).point (show (⟨p.comp f⟩ : (Hull.scheme H).Point _) = u from
      Point.ext hf)
  have h₁ : reduce I (x*g⁻¹) = 1 := by rw [map_mul,map_inv,he',mul_inv_cancel]
  have h₂ := (U.points R).mul_mem hu ((U.points R).inv_mem
    (points_le (V := closed H) hw hg))
  obtain ⟨y,hy,z,hz,heq⟩ := near_factor (W := closed H) hv hw
    (by rw [tangent_closed]; exact ht) h m hm h₁ h₂
  exact ⟨y,hy,z*g,((closed H).points R).mul_mem hz hg,by
    rw [← mul_assoc,heq,inv_mul_cancel_right]⟩

end PhaseTwo.ManuscriptOrbit
