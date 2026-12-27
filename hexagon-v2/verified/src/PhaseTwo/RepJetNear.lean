import PhaseTwo.RepJetRelative

/-!
# A common denominator for an inverse to relative Frobenius
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open _root_.PhaseTwo.Branch
open scoped TensorProduct
variable {T : Type} [CommRing T] [Algebra K T]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S} {u : S →ₐ[K] K}

structure InverseAt (h : T →ₐ[K] S) (t : T) : Prop where
  eq : ∀ x y, h x = h y → t*x = t*y
  onto : ∀ s, ∃ x, h x = h t * s

theorem jet_kills [IsNoetherianRing T] (hh : JetAt h u) :
    ∃ t : T, u (h t) = 1 ∧ ∀ a b, h a = h b → t*a = t*b := by
  let v := u.comp h
  obtain ⟨e,he,hz⟩ := krull_intersection_factor (RingHom.ker v)
  refine ⟨1-e,?_,fun a b hab => ?_⟩
  · change v (1-e) = 1
    rw [map_sub,map_one,RingHom.mem_ker.mp he,sub_zero]
  have hm (n : ℕ) : a-b ∈ (RingHom.ker v)^n := by
    apply (hh.power_iff n _).mp
    rw [map_sub,hab,sub_self]
    exact Submodule.zero_mem _
  rw [← sub_eq_zero,← mul_sub,sub_mul,hz _ hm,one_mul,sub_self]

theorem frob_image_span [CharP S 2] (P : FrobSquare f i j h) {s : S}
    (hs : Push.put 1 s ∈ imageSpan f 1) : ∃ t, h t = s := by
  have he (x : Push S 1) (hx : x ∈ imageSpan f 1) : ∃ t, h t = (Push.put 1).symm x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r,rfl⟩ := hy
      exact ⟨i r,P.left r⟩
    | zero => exact ⟨0,(map_zero h).trans (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,map_add,ha,hb]⟩
    | smul a x _ hx =>
      obtain ⟨b,hb⟩ := hx
      refine ⟨j a*b,?_⟩
      rw [map_mul,P.right,hb]
      rfl
  exact he _ hs

theorem FrobSquare.near [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K S]
    [IsNoetherianRing T] (P : FrobSquare f i j h) (hf : JetAt f u) :
    ∃ t : T, u (h t) = 1 ∧ InverseAt h t := by
  let := u.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K S) 2 (by decide)
  obtain ⟨e,he,hq⟩ := jet_kills (P.jet hf)
  obtain ⟨d,hd,hr⟩ := (approx_of_jet hf).near 1
  refine ⟨j d * e,by rw [map_mul,map_mul,he,P.right,map_pow,hd,one_pow,one_mul],?_,?_⟩
  · intro x y hxy
    rw [mul_assoc,mul_assoc,hq _ _ hxy]
  intro s
  obtain ⟨x,hx⟩ := frob_image_span P (hr s)
  refine ⟨x*e,?_⟩
  rw [map_mul,map_mul,P.right,hx,pow_one]
  ac_rfl


end PhaseTwo.Rep
