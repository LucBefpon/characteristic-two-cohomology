import PhaseTwo.EtaleSquare

/-!
# Factoring a nilpotent surjection into square-zero extensions
-/
namespace PhaseTwo.Etale
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R S T D E : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [CommRing D] [CommRing E] [Algebra K R] [Algebra K S] [Algebra K T]
    [Algebra K D] [Algebra K E]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S}
    {t : T} {x : S →ₐ[K] K} {z : D →ₐ[K] E}

theorem peel {n : ℕ} (hz : Function.Surjective z) (hn : (RingHom.ker z)^(n+1+1) = ⊥) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra K L) (p : D →ₐ[K] L) (y : L →ₐ[K] E),
      y.comp p = z ∧ Function.Surjective p ∧ Function.Surjective y ∧
      (RingHom.ker p)^2 = ⊥ ∧ (RingHom.ker y)^(n+1) = ⊥ := by
  let I := (RingHom.ker z)^(n+1)
  let p := Ideal.Quotient.mkₐ K I
  let y := Ideal.Quotient.liftₐ I z
    (show I ≤ RingHom.ker z from Ideal.pow_le_self (by omega : n+1 ≠ 0))
  have hp : Function.Surjective p := Ideal.Quotient.mkₐ_surjective K _
  refine ⟨D ⧸ I,inferInstance,inferInstance,p,y,rfl,hp,?_,?_,?_⟩
  · intro u
    obtain ⟨d,rfl⟩ := hz u
    exact ⟨p d,rfl⟩
  · have he : RingHom.ker p = (RingHom.ker z)^(n+1) := Ideal.Quotient.mkₐ_ker K I
    rw [he,← pow_mul]
    exact le_bot_iff.mp ((Ideal.pow_le_pow_right (by omega : n+1+1 ≤ (n+1)*2)).trans hn.le)
  have he : RingHom.ker y = (RingHom.ker z).map p := by
    ext u
    obtain ⟨d,rfl⟩ := hp u
    rw [Ideal.mem_map_iff_of_surjective p hp]
    constructor
    · exact fun h => ⟨d,h,rfl⟩
    rintro ⟨e,he,hp⟩
    rw [← hp]
    exact he
  rw [he,← Ideal.map_pow]
  exact Ideal.map_quotient_self _

variable [CharP K 2]

theorem lift_order (P : FrobSquare f i j h) (Q : InverseAt h t) (n : ℕ) :
    ∀ {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
      {z : D →ₐ[K] E}, Function.Surjective z → (RingHom.ker z)^(n+1) = ⊥ →
      ∀ (a : R →ₐ[K] D) (u : S →ₐ[K] E), z.comp a = u.comp f → IsUnit (u (h t)) →
      ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  induction n with
  | zero =>
    intro D E _ _ _ _ z hz hn
    apply square_lift P Q hz
    rw [pow_one] at hn
    rw [hn,sq,Ideal.bot_mul]
  | succ n ih =>
    intro D E _ _ _ _ z hz hn a u ha hu
    obtain ⟨L,_,_,p,y,hp,hp',hy,hp₂,hy'⟩ := peel hz hn
    obtain ⟨b,⟨hb,hb'⟩,hb₁⟩ := ih hy hy' (p.comp a) u
      (by rw [← AlgHom.comp_assoc,hp,ha]) hu
    have ht : IsUnit (b (h t)) := by
      apply lift_unit hy ⟨_,hy'⟩
      rw [← AlgHom.comp_apply,hb]
      exact hu
    obtain ⟨d,⟨hd,hd'⟩,hd₁⟩ := square_lift P Q hp' hp₂ a b hb'.symm ht
    refine ⟨d,⟨by rw [← hp,AlgHom.comp_assoc,hd,hb],hd'⟩,?_⟩
    rintro c ⟨hc,hc'⟩
    apply hd₁
    exact ⟨hb₁ (p.comp c) ⟨by rw [← AlgHom.comp_assoc,hp,hc],
      by rw [AlgHom.comp_assoc,hc']⟩,hc'⟩

theorem lift_nil (P : FrobSquare f i j h) (Q : InverseAt h t)
    (hz : Function.Surjective z) (hn : IsNilpotent (RingHom.ker z))
    (a : R →ₐ[K] D) (u : S →ₐ[K] E) (ha : z.comp a = u.comp f)
    (hu : IsUnit (u (h t))) :
    ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  obtain ⟨n,hn⟩ := hn
  exact lift_order P Q n hz (by rw [pow_succ,hn,zero_mul]; rfl) a u ha hu

end
end PhaseTwo.Etale

