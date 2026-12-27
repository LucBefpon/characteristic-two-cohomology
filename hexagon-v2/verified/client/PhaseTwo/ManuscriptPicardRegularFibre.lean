import PhaseTwo.ManuscriptPicardRegularDivisibility

/-!
# Normality of a complete intersection smooth in codimension one

On each principal chart use avoidance in the ambient ring twice.
The first application kills nilpotents. In the second, an extra
equation cuts out the divisor of a denominator. This proves that
any integral fraction extends over the bad locus.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

open CharTwo PhaseTwo.Rep
variable {K A R S : Type} [Field K] [CommRing A] [CommRing R] [CommRing S] {c : A}

theorem zero_of_powers [IsNoetherianRing R] (q : R →+* A) (hq : Function.Surjective q)
    {J : Ideal A} {r : ℕ} (hs : Sequence (RingHom.ker q) ⊥ r)
    (hc : Codim (J.comap q) (r+1)) {x : A} (hx : ∀ t ∈ J, ∃ n : ℕ, t^n*x = 0) : x = 0 := by
  obtain ⟨u,rfl⟩ := hq x
  apply RingHom.mem_ker.mp
  refine membership hs hc ?_
  intro t ht
  obtain ⟨n,hn⟩ := hx (q t) ht
  exact ⟨n,by rw [RingHom.mem_ker,map_mul,map_pow,hn]⟩

theorem dvd_of_powers [IsNoetherianRing R] [IsDomain A] (q : R →+* A)
    (hq : Function.Surjective q) {J : Ideal A} {r : ℕ} (hs : Sequence (RingHom.ker q) ⊥ r)
    (hc : Codim (J.comap q) (r+2)) {d x : A} (hd : d ≠ 0)
    (hx : ∀ t ∈ J, ∃ n : ℕ, d ∣ t^n*x) : d ∣ x := by
  obtain ⟨u,rfl⟩ := hq x
  obtain ⟨a,rfl⟩ := hq d
  have hr : Regular (RingHom.ker q) a := by
    intro y hy
    rw [RingHom.mem_ker,map_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left hd
  have hm : u ∈ adjoin (RingHom.ker q) a := by
    refine membership (hs.append hr) hc ?_
    intro t ht
    obtain ⟨n,y,hy⟩ := hx (q t) ht
    obtain ⟨b,rfl⟩ := hq y
    exact ⟨n,mem_adjoin.mpr
      ⟨b,by rw [RingHom.mem_ker,map_sub,map_mul,map_mul,map_pow,hy,sub_self]⟩⟩
  obtain ⟨b,hb⟩ := mem_adjoin.mp hm
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hb
  exact ⟨q b,hb⟩

variable [Algebra K A]

/-- A complete intersection chart, with the codimension requirement
expressed as a lower bound on the grade of the bad locus in its ambient ring. -/
def Presentation (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (q : R →+* A) (r : ℕ) (J : Ideal A),
    Function.Surjective q ∧ Sequence (RingHom.ker q) ⊥ r ∧ Codim (J.comap q) (r+2) ∧
    ∀ t ∈ J, ¬ IsNilpotent t → InfSmooth K (Localization.Away t)

def LocallyPresented (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ P : Ideal A, P.IsMaximal → ∃ c ∉ P, Presentation K (Localization.Away c)

variable [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
include p

theorem Presentation.reduced (h : Presentation K A) (ho : OneComponent A) : IsReduced A := by
  obtain ⟨R,_,_,q,r,J,hq,hs,hc,hm⟩ := h
  rw [isReduced_iff]
  intro x hx
  refine zero_of_powers q hq hs hc.weaken ?_
  intro t ht
  by_cases hn : IsNilpotent t
  · obtain ⟨n,hn⟩ := hn
    exact ⟨n,by rw [hn,zero_mul]⟩
  obtain ⟨hd,_⟩ := ho.smooth_away p hn (hm t ht hn)
  exact clear_zero (hx.map _).eq_zero

theorem Presentation.normal [IsDomain A] (h : Presentation K A) (ho : OneComponent A) :
    IsIntegrallyClosed A := by
  obtain ⟨R,_,_,q,r,J,hq,hs,hc,hm⟩ := h
  apply normal_of_extends
  intro d x hd hx
  refine dvd_of_powers q hq hs hc hd ?_
  intro t ht
  by_cases hn : IsNilpotent t
  · exact ⟨1,by rw [hn.eq_zero,pow_one,zero_mul]; exact dvd_zero _⟩
  obtain ⟨_,hi⟩ := ho.smooth_away p hn (hm t ht hn)
  have ht' : t ≠ 0 := fun he => hn ⟨1, by rw [pow_one,he]⟩
  exact clear_dvd ht' (hx _ _ (away_injective ht'))

theorem LocallyPresented.normal (h : LocallyPresented K A) (ho : OneComponent A) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have hr : IsReduced A := by
    rw [isReduced_iff]
    intro x hx
    apply local_zero
    intro P hP
    obtain ⟨c,hc,hd⟩ := h P hP
    have hn : ¬ IsNilpotent c := by
      rintro ⟨n,hn⟩
      exact hc (hP.isPrime.mem_of_pow_mem n (by rw [hn]; exact P.zero_mem))
    let := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
      (OrbitOpen.away_finiteType c)
    let := hd.reduced p (ho.away hn)
    exact ⟨c,hc,(hx.map _).eq_zero⟩
  let := ho.domain
  refine ⟨ho.domain,normal_of_extends ?_⟩
  intro d a hd ha
  apply local_dvd
  intro P hP
  obtain ⟨c,hc,hq⟩ := h P hP
  have hc' : c ≠ 0 := fun he => hc (he.symm ▸ P.zero_mem)
  let := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
    (OrbitOpen.away_finiteType c)
  let := IsLocalization.Away.isDomain (Localization.Away c) hc'
  let := hq.normal p (ho.away (fun hn => hc' hn.eq_zero))
  exact ⟨c,hc,ha _ _ (away_injective hc')⟩

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
