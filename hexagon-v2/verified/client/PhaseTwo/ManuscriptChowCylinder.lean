import PhaseTwo.ManuscriptChowCodim
import PhaseTwo.ParityHomotopy

/-!
# Cutting a branch in the cylinder through the prescribed point
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Polynomial Algebra
variable [Algebra F R] [Algebra F A] {a b : F}

theorem cut_cylinder [IsDomain A] [FiniteType F A]
    (hd : trdeg F A = 3) (p : A[X] →ₐ[F] F) (y : Fin 4 → A[X])
    (hy : ∀ i, p (y i) = 0) :
    ∃ P : Ideal A[X], P.IsPrime ∧ P < RingHom.ker p ∧ y 1 ∈ P ∧ y 2 ∈ P ∧ y 3 ∈ P := by
  let l := [y 1,y 2,y 3]
  let : (RingHom.ker p).IsMaximal := RingHom.ker_isMaximal_of_surjective p
    (fun x => ⟨algebraMap F A[X] x,p.commutes x⟩)
  by_contra hn
  have h : Isolated (RingHom.ker p) l := by
    constructor
    · intro x hx
      simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> exact hy _
    intro P hP hlt hs
    exact hn ⟨P,hP,hlt,hs _ (by simp [l]),hs _ (by simp [l]),hs _ (by simp [l])⟩
  have hh := local_bound F h
  rw [← trdeg_add_eq F A (A := A[X]),hd,Polynomial.trdeg_of_isDomain] at hh
  exact (show ¬(3 : ℕ) + 1 ≤ l.length by simp [l]) (by exact_mod_cast hh)

theorem not_vertical (o : A →ₐ[F] F) (I : Ideal R) (f : R →ₐ[F] A[X])
    (he : I.map ((evaluate F 0).comp f) = RingHom.ker o)
    {P : Ideal A[X]} (hlt : P < RingHom.ker (o.comp (evaluate F 0)))
    (hp : ∀ y ∈ I, f y ∈ P) : X ∉ P := by
  intro hx
  have h (z : A[X]) : z - C (z.eval 0) ∈ P := by
    have hd : X - C (0 : A) ∣ z - C (z.eval 0) := X_sub_C_dvd_sub_C_eval
    rw [map_zero,sub_zero] at hd
    exact P.mem_of_dvd hd hx
  let c : A →ₐ[F] A[X] := CAlgHom
  have hle : RingHom.ker o ≤ P.comap c := by
    rw [← he]
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    have hz := P.sub_mem (hp y hy) (h (f y))
    rw [sub_sub_cancel] at hz
    exact hz
  apply hlt.not_ge
  intro y hy
  have hv : C (y.eval 0) ∈ P := hle hy
  have hz := P.add_mem (h y) hv
  rwa [sub_add_cancel] at hz

theorem cut_norm [IsDomain A] [FiniteType F A] (hd : trdeg F A = 3)
    (o : A →ₐ[F] F) (f : R →ₐ[F] A[X]) (u v : Fin 4 → R)
    (h : quad a b u v = 0) (he : (Ideal.span (Set.range u)).map ((evaluate F 0).comp f) =
      RingHom.ker o) (hv : o (evaluate F 0 (f (v 0))) = 1) :
    ∃ P : Ideal A[X], P.IsPrime ∧ P ≤ RingHom.ker (o.comp (evaluate F 0)) ∧ X ∉ P ∧
      ∀ y ∈ localPart ((o.comp (evaluate F 0)).comp f) (Ideal.span (Set.range u)), f y ∈ P := by
  let I := Ideal.span (Set.range u)
  let p := o.comp (evaluate F (0 : A))
  have hz (i : Fin 4) : p (f (u i)) = 0 :=
    he.le (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨P,hP,hlt,h₁,h₂,h₃⟩ := cut_cylinder hd p (f ∘ u) hz
  let q := (Ideal.Quotient.mkₐ F P).comp f
  have hh := congrArg q h
  rw [quad_map,map_zero] at hh
  have hq₁ : q (u 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h₁
  have hq₂ : q (u 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h₂
  have hq₃ : q (u 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h₃
  simp only [quad,Function.comp_apply,hq₁,hq₂,hq₃,zero_mul,mul_zero,add_zero] at hh
  have hq₀ := (mul_eq_zero.mp hh).resolve_right (by
    intro he'
    have hn : f (u 0 + v 0) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (show q (u 0 + v 0) = 0 by rw [map_add,he'])
    have hzero : p (f (u 0 + v 0)) = 0 := hlt.le hn
    rw [map_add,map_add,hz,show p (f (v 0)) = 1 from hv,zero_add] at hzero
    exact one_ne_zero hzero)
  have hle : I ≤ RingHom.ker q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change q (u i) = 0
    fin_cases i <;> assumption
  have hk : RingHom.ker q ≤ RingHom.ker (p.comp f) := fun y hy => hlt.le
    (Ideal.Quotient.eq_zero_iff_mem.mp (show q y = 0 from hy))
  exact ⟨P,hP,hlt.le,not_vertical o I f he hlt (fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.mp (show q y = 0 from hle hy)),fun y hy =>
      Ideal.Quotient.eq_zero_iff_mem.mp (show q y = 0 from localPart_le q hle hk hy)⟩

end
end PhaseTwo.ManuscriptChow
