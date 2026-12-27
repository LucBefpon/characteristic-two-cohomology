import CharTwo.LocalSpectrum

/-!
# Uniqueness of the component at a point of maximal possible dimension

A full-dimensional chain through the point contracts from the chosen
affine component. In a local domain, the kernel of localization is
prime and lies below every prime of that chain. A strict inclusion
would give one more step. In particular every curve or irreducible
family through the point lies on the chosen component.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {R A : Type} [CommRing R] [CommRing A]

def atKernel (M : Ideal R) [M.IsPrime] : Ideal R :=
  RingHom.ker (algebraMap R (Localization.AtPrime M))

instance (M : Ideal R) [M.IsPrime] [IsDomain (Localization.AtPrime M)] :
    (atKernel M).IsPrime := RingHom.ker_isPrime _

theorem atKernel_iff (M : Ideal R) [M.IsPrime] (a : R) :
    a ∈ atKernel M ↔ ∃ b ∉ M, b*a = 0 := by
  rw [atKernel, RingHom.mem_ker, IsLocalization.map_eq_zero_iff M.primeCompl]
  exact ⟨fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩,fun ⟨b,hb,h⟩ => ⟨⟨b,hb⟩,h⟩⟩

theorem atKernel_le {P M : Ideal R} [hp : P.IsPrime] [M.IsPrime] (h : P ≤ M) :
    atKernel M ≤ P := by
  intro a ha
  obtain ⟨b,hb,he⟩ := (atKernel_iff M a).mp ha
  exact (hp.mem_or_mem (show b*a ∈ P by rw [he]; exact P.zero_mem)).resolve_left (fun h' => hb (h h'))

theorem atKernel_eq_head (M : Ideal R) [M.IsPrime] [IsDomain (Localization.AtPrime M)]
    (p : LTSeries (PrimeSpectrum R)) (hle : p.last.asIdeal ≤ M)
    (hd : ringKrullDim (Localization.AtPrime M) ≤ ↑p.length) : atKernel M = p.head.asIdeal := by
  have h : p.head.asIdeal ≤ M :=
    (show p.head.asIdeal ≤ p.last.asIdeal from p.strictMono.monotone (Fin.zero_le _)).trans hle
  apply (atKernel_le h).eq_of_not_lt
  intro hlt
  let r := p.cons ⟨atKernel M,inferInstance⟩ hlt
  have hr : ↑(p.length+1) ≤ ringKrullDim (Localization.AtPrime M) := by
    apply (le_at_dim_iff M).mpr
    refine ⟨r,?_,?_⟩
    · change 0 + p.length + 1 = _
      rw [zero_add]
    · rw [show r = _ from rfl,RelSeries.last_cons]
      exact hle
  exact (Nat.not_succ_le_self _) (Nat.cast_le.mp (hr.trans hd))

namespace Squares
variable {f : R →+* A} (h : Squares f) [IsDomain A]
include h

theorem kernel_eq (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]
    (M : Ideal R) [M.IsMaximal] (hm : RingHom.ker f ≤ M) [IsDomain (Localization.AtPrime M)]
    (hd : ringKrullDim (Localization.AtPrime M) ≤ ringKrullDim A) :
    RingHom.ker f = atKernel M := by
  obtain ⟨n,hn⟩ := affine_dim K A
  obtain ⟨p,hp,hle,hker⟩ := h.component_chain K M hm hn.ge
  let := RingHom.ker_isPrime f
  refine le_antisymm ?_ (atKernel_le hm)
  rw [atKernel_eq_head M p hle]
  · exact hker
  · rw [hp, ← hn]; exact hd

theorem family (K : Type) [Field K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]
    (M : Ideal R) [M.IsMaximal] (hm : RingHom.ker f ≤ M) [IsDomain (Localization.AtPrime M)]
    (hd : ringKrullDim (Localization.AtPrime M) ≤ ringKrullDim A)
    {B : Type} [CommRing B] [IsDomain B] (u : R →+* B) (hu : RingHom.ker u ≤ M) :
    RingHom.ker f ≤ RingHom.ker u := by
  rw [h.kernel_eq K M hm hd]
  let := RingHom.ker_isPrime u
  exact atKernel_le hu

end Squares
end
end CharTwo.Local
