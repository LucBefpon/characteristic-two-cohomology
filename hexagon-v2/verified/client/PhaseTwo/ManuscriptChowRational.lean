import PhaseTwo.ManuscriptChowIntegralFaces

/-!
# Rational equivalence by proper faces of integral subvarieties of X × A¹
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

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable {r : R →ₐ[F] A} {t : A} {c : F} {I J : Ideal R} {L : Ideal A}

variable [Algebra.FiniteType F R]
variable (F R) in
def rational : Submodule ℤ (IntegralCycles F R) :=
  Submodule.span ℤ { z | ∃ (I J : Ideal R) (hi : (codimThree F R).bound I) (hj : (codimThree F R).bound J),
    IntegralJoined F I J ∧ z = fundamental F I hi - fundamental F J hj }

variable (F R) in
abbrev PrimeChow := IntegralCycles F R ⧸ rational F R

theorem EndAt.vertical (e : EndAt r t c I) (h : (codimThree F R).bound I)
    (hx : delta t c ∈ L) (c' : F) : Leading r t c' L 0 := by
  intro P
  obtain ⟨k,hk,_⟩ := e.section_length h L P
  have he : cut L (delta t c) = L := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  rw [he] at hk
  rw [Finsupp.zero_apply]
  exact thick_finite _ (hk.symm ▸ ENat.natCast_ne_top k) _

theorem family_components (g : Generated F r t) (e : EndAt r t 0 I) (e' : EndAt r t 1 J)
    (hi : (codimThree F R).bound I) (hj : (codimThree F R).bound J) (L : Ideal A) :
    ∃ z w, Leading r t 0 L z ∧ Leading r t 1 L w ∧ z-w ∈ rational F R := by
  let := finite_generated g
  let := Algebra.FiniteType.isNoetherianRing F A
  induction L using WellFoundedGT.induction with
  | ind L ih =>
    by_cases h : delta t (0 : F) ∈ L
    · exact ⟨0,0,e.vertical hi h 0,e.vertical hi h 1,by simp⟩
    by_cases h' : delta t (1 : F) ∈ L
    · exact ⟨0,0,e'.vertical hj h' 0,e'.vertical hj h' 1,by simp⟩
    by_cases hp : L.IsPrime
    · exact ⟨_,_,e.section_leading hi (section_regular h),
        e'.section_leading hj (section_regular h'),Submodule.subset_span (s := {z | ∃ (I J : Ideal R) (hi : (codimThree F R).bound I)
          (hj : (codimThree F R).bound J), IntegralJoined F I J ∧
          z = fundamental F I hi - fundamental F J hj})
          ⟨_,_,_,_,prime_family g e e' h h',rfl⟩⟩
    have htop : L ≠ ⊤ := by rintro rfl;exact h Submodule.mem_top
    rw [Ideal.isPrime_iff,and_iff_right htop] at hp
    push Not at hp
    obtain ⟨x,y,hxy,hx,hy⟩ := hp
    have he : L < residual L x := lt_of_le_not_ge (fun z hz => L.mul_mem_left x hz)
      (fun hl => hy (hl hxy))
    have hf : L < cut L x := lt_of_le_not_ge le_sup_left (fun hl => hx (hl (cut_mem _ _)))
    obtain ⟨z,w,hz,hw,hzw⟩ := ih _ he
    obtain ⟨a,b,ha,hb,hab⟩ := ih _ hf
    exact ⟨_,_,hz.split ha,hw.split hb,by rw [add_sub_add_comm];exact (rational F R).add_mem hzw hab⟩

end
end PhaseTwo.ManuscriptChow
