import PhaseTwo.ManuscriptEarlyKoszulWeak

/-! # The degree-zero test and induction on multidegrees -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

omit [Fintype I] in
theorem lower_mul {P : D I → Prop} {u : A} {x : B}
    (hu : u ∈ R (a-b)) (hx : x ∈ lowerSpan M b P) :
    u • x ∈ lowerSpan M a P := by
  induction hx using Submodule.span_induction with
  | zero => rw [smul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [smul_add];exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [smul_comm];exact Submodule.smul_mem _ c hx
  | mem _ hm =>
    obtain ⟨c,v,y,hp,hv,hy,rfl⟩ := hm
    exact Submodule.subset_span ⟨c,u*v,y,hp,R.mul_at hu hv (by abel),hy,(mul_smul u v y).symm⟩

theorem Reduces.generated (h : Reduces M r) : Generated M r := by
  suffices ∀ m : ℕ, ∀ a : D I, size a ≤ m → M a ≤ lowerSpan M a (fun b => size b ≤ r) from
    fun a => this (size a).toNat a (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ha
    rcases lt_or_ge (r : ℤ) (size a) with hu|hu
    · apply (h a hu).trans
      apply Submodule.span_le.mpr
      rintro _ ⟨b,c,y,hb,hc,hy,rfl⟩
      exact lower_mul hc (ih (size b).toNat (by omega) b (by omega) hy)
    · intro x hx
      exact Submodule.subset_span ⟨a,1,x,hu,by rw [sub_self];exact R.unit,hx,(one_smul A x).symm⟩

theorem Linear.reduces (h : Linear M n r) : Reduces M r := by
  intro a ha y hy
  let f := Arrow.zero R (origin I) (origin I)
  let x : (origin I).idx → B := fun _ => y
  have hx : x ∈ trivialCycles f M a :=
    h 0 (Nat.zero_le _) f Stage.start a (by omega) (cycles_origin.mpr hy)
  change x () ∈ _
  clear_value x
  induction hx using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul c _ _ hu => exact Submodule.smul_mem _ c hu
  | mem u hu =>
    apply Submodule.subset_span
    change Basic f M a u at hu
    cases hu with
    | @low b c z hb hc hz => exact ⟨b,c,z (),hb,hc,cycles_origin.mp hz,rfl⟩
    | @coeff b v z hb hv hz => exact ⟨b,z (),v,hb,cycles_origin.mp hz,hv,rfl⟩

theorem Linear.generated (h : Linear M n r) : Generated M r := h.reduces.generated

theorem Generated.linear (h : Generated M r) : Linear M 0 r := by
  intro j hj X Y f hf
  have hj' : j = 0 := by omega
  subst j
  cases hf
  intro a ha x hx
  let f := Arrow.zero R (origin I) (origin I)
  have lift (v : B) (hv : v ∈ M a) :
      (fun _ : (origin I).idx => v) ∈ trivialCycles f M a := by
    have hu := h a hv
    clear hv
    induction hu using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h₁ => exact Submodule.smul_mem _ c h₁
    | mem _ hm =>
      obtain ⟨b,c,y,hb,hc,hy,rfl⟩ := hm
      exact (Basic.low (f := f) (show size b < size a by omega) hc
        ((cycles_origin (x := fun _ => y)).mpr hy)).mem
  have he : x = fun _ => x () := by funext i;cases i;rfl
  rw [he]
  exact lift _ (cycles_origin.mp hx)

end
end PhaseTwo.Manuscript.Koszul
