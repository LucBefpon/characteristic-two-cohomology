import PhaseTwo.MultiplicityNumerical

/-!
# Equality of multiplicities after generically trivial nilpotents

If J is a homogeneous prime of square-zero elements, each annihilated
outside J, all the intermediate homogeneous quotients have the same
top difference. At each step the error is bounded by a proper
hypersurface in the domain quotient. Its top difference is zero.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R} {i d : ℕ} {x : Tangent m} {I J : Ideal (Tangent m)} {e : ℤ}

theorem hypersurface_drop (hfin : ∀ n, Module.Finite K (piece K m n))
    (hJ : Graded J) (hp : J.IsPrime) (hx : x ∈ piece K m i) (hne : x ∉ J)
    (h : Reaches (count K J) d e) : Reaches (count K (plus J x)) d 0 := by
  have he : colon J x = J := le_antisymm (fun y hy =>
    (hp.mem_or_mem (mem_colon.mp hy)).resolve_left hne) (le_colon _ _)
  have hr : (fun n => count K (plus J x) (n+i)) =
      (fun n => count K J (n+i) - count K J n) := by
    funext n
    rw [count_recurrence hfin hJ hx,he,add_sub_cancel_right]
  apply (Reaches.shift_iff i).mp
  rw [hr]
  simpa using ((Reaches.shift_iff i).mpr h).sub h

theorem count_compare [IsNoetherianRing (Tangent m)]
    (hfin : ∀ n, Module.Finite K (piece K m n))
    (hJ : Graded J) (hp : J.IsPrime) (hsq : ∀ x ∈ J, x^2 = 0)
    (hkill : ∀ x ∈ J, ∃ y, y ∉ J ∧ y*x = 0)
    (h : Reaches (count K J) d e) (hI : Graded I) (hle : I ≤ J) :
    Reaches (count K I) d e := by
  let := IsNoetherian.wf (inferInstance : IsNoetherian (Tangent m) (Tangent m))
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases hji : J ≤ I
    · rwa [le_antisymm hle hji]
    obtain ⟨i,x,hx,hxJ,hxI,hl⟩ := hJ.socle K hsq hji
    obtain ⟨j,y,hy,hyJ,hxy⟩ := exists_homogeneous_denominator hx (hkill x hxJ)
    have h₁ : plus I x ≤ J := sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr hxJ)
    have h₂ : plus J y ≤ colon I x := by
      refine sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      rw [mem_colon,hxy]
      exact I.zero_mem
    have he := ih (plus I x) (lt_plus hxI) (hI.plus_ideal hx) h₁
    have hd := hypersurface_drop hfin hJ hp hy hyJ h
    have hz := (count_numerical hfin (hI.colon_ideal hx)).bounded hd
      (count_nonneg hfin _) (count_antitone hfin h₂)
    apply (Reaches.shift_iff i).mp
    have hr := funext (count_recurrence hfin hI hx)
    rw [hr]
    simpa using ((Reaches.shift_iff i).mpr he).add hz

theorem common_difference [IsNoetherianRing (Tangent m)]
    (hfin : ∀ n, Module.Finite K (piece K m n))
    (hJ : Graded J) (hp : J.IsPrime) (hsq : ∀ x ∈ J, x^2 = 0)
    (hkill : ∀ x ∈ J, ∃ y, y ∉ J ∧ y*x = 0) :
    ∃ d e, 0 < e ∧ Reaches (count K (⊥ : Ideal (Tangent m))) d e ∧
      Reaches (count K J) d e := by
  obtain ⟨d,e,hpos,he⟩ := (count_numerical hfin hJ).positive
    (count_nonneg hfin J) (count_positive hfin hp.ne_top)
  exact ⟨d,e,hpos,count_compare hfin hJ hp hsq hkill he (Graded.bot m) bot_le,he⟩

end
end PhaseTwo.Multiplicity
