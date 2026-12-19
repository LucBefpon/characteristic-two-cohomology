import CharTwo.LocalHullNormal

/-!
# Testing the unipotent radical over an algebraically closed base

First the rational criterion makes every element of any rational
normal unipotent subgroup central, by applying it to commutators
with that element. All specializations of a connected geometric
unipotent radical then generate a connected central unipotent subgroup.
This proves the extension-field criterion from the rational one.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {H : Subgroup (G.Point K)} {x : G.Point K}

def commutators (x : G.Point K) : Set (G.Point K) :=
  Set.range fun g => g*x*g⁻¹*x⁻¹

theorem commutators_normal (x : G.Point K) : (Subgroup.closure (commutators x)).Normal := by
  constructor
  intro y hy g
  let D := Subgroup.closure (commutators x)
  change y ∈ D.comap (MulAut.conj g).toMonoidHom
  apply (Subgroup.closure_le _).mpr _ hy
  rintro _ ⟨z,rfl⟩
  have hm (a) : a*x*a⁻¹*x⁻¹ ∈ D := Subgroup.subset_closure (k := commutators x) ⟨a,rfl⟩
  have h := D.mul_mem (hm (g*z)) (D.inv_mem (hm g))
  change g*(z*x*z⁻¹*x⁻¹)*g⁻¹ ∈ D
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using h

theorem commutators_connected (x : G.Point K)
    (hc : G.Connected (Set.univ : Set (G.Point K))) :
    G.Connected (Subgroup.closure (commutators x) : Set (G.Point K)) := by
  apply connected_closure
  · let p := G.generic * base A x * G.generic⁻¹ * (base A x)⁻¹
    have he (g : G.Point K) : Point.extend g.eval p = g*x*g⁻¹*x⁻¹ := by
      simp only [p,map_mul,map_inv,extend_generic,extend_base];rfl
    simpa only [he,Set.image_univ,commutators] using connected_image hc p
  · exact ⟨1,by simp⟩

def RationalRadical (G : AffineGroup K A) : Prop :=
  ∀ H : Subgroup (G.Point K), H.Normal → G.Closed (H : Set (G.Point K)) →
    G.Connected (H : Set (G.Point K)) → G.Unipotent H → H = ⊥

variable [CharP K 2] [Algebra.FiniteType K A]

theorem RationalRadical.kill (h : RationalRadical G) (hn : H.Normal)
    (hc : G.Connected (H : Set (G.Point K))) (hu : G.Unipotent H) : H = ⊥ := by
  apply le_bot_iff.mp
  exact (le H).trans (h _ (normal H hn) (closed H) (connected H hc) (unipotent H hu)).le

theorem RationalRadical.central (h : RationalRadical G)
    (hc : G.Connected (Set.univ : Set (G.Point K))) (hn : H.Normal) (hu : G.Unipotent H) :
    H ≤ Subgroup.center _ := by
  intro x hx
  have hl : Subgroup.closure (commutators x) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    exact H.mul_mem (hn.conj_mem _ hx g) (H.inv_mem hx)
  have he := h.kill (commutators_normal x) (commutators_connected x hc) (fun y hy => hu y (hl hy))
  apply Subgroup.mem_center_iff.mpr
  intro g
  have he' : g*x*g⁻¹*x⁻¹ ∈ Subgroup.closure (commutators x) :=
    Subgroup.subset_closure (k := commutators x) ⟨g,rfl⟩
  rw [he,Subgroup.mem_bot,mul_inv_eq_one] at he'
  exact mul_inv_eq_iff_eq_mul.mp he'

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem unipotent_generated {S : Set (G.Point K)} (hc : Subgroup.closure S ≤ Subgroup.center _)
    (hu : ∀ x ∈ S, ∃ n : ℕ, x ^ (2^n : ℕ) = 1) : G.Unipotent (Subgroup.closure S) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨0,one_pow _⟩
  | mem x hx => exact hu x hx
  | inv g _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,by rw [inv_pow,hn,inv_one]⟩
  | mul g f _ hf ih ig =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := ig
    have he : Commute g f := Subgroup.mem_center_iff.mp (hc hf) g
    exact ⟨m+n,by rw [he.mul_pow,Nat.pow_add,pow_mul,hm,one_pow,one_mul,mul_comm,pow_mul,hn,one_pow]⟩

theorem RationalRadical.geometric [IsAlgClosed K] (h : RationalRadical G)
    (hc : G.Connected (Set.univ : Set (G.Point K))) : G.TrivialRadical := by
  intro L _ _ _ U hn _ hu hp
  let S := specializations (U : Set (G.Point L))
  have he (x) (hx : x ∈ S) : ∃ H : Subgroup (G.Point K), H.Normal ∧ G.Unipotent H ∧ x ∈ H := by
    obtain ⟨u,hu,hx'⟩ := hx
    exact hx'.subgroup hu hn hp
  have hs : Subgroup.closure S ≤ Subgroup.center _ := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨H,hn,hu,hx⟩ := he x hx
    exact h.central hc hn hu hx
  have hs' : G.Unipotent (Subgroup.closure S) := by
    apply unipotent_generated hs
    intro x hx
    obtain ⟨H,_,hu,hx⟩ := he x hx
    exact hu x hx
  have hc' : G.Connected (Subgroup.closure S : Set (G.Point K)) :=
    connected_closure (specialize_connected hu) ⟨1,U.one_mem,one_specializes⟩
  have hb := h.kill (Subgroup.normal_of_le_center hs) hc' hs'
  exact trivial_of_specializations (fun x hx => (Subgroup.eq_bot_iff_forall _).mp hb x
    (Subgroup.subset_closure hx))

end
end CharTwo.AffineGroup.Hull
