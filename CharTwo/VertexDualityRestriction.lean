import CharTwo.VertexDualityHomogeneous

/-!
# Identification with the actual Ext cochains of the quotient
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    {R : Type} [CommRing R] [Algebra P R] {π : T →ₐ[P] R}

structure QuotientBy (q : ι → T) (S : Finset ι) (π : T →ₐ[P] R) : Prop where
  onto : Function.Surjective π
  kernel : ∀ t, π t = 0 ↔ t ∈ ideal q S

theorem mem_boundary (x : extCycles K P R n) :
    x ∈ extBoundaries K P R n ↔ Boundary (fun _ : Unit => (0 : R)) ∅ x.val := by
  cases n with
  | zero =>
    rw [boundary_initial,extBoundaries,ite_eq_left rfl,Submodule.mem_bot]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  | succ n =>
    rw [mem_extBoundaries]
    exact ⟨fun ⟨b,h⟩ => ⟨b,fun e => False.elim (Nat.succ_ne_zero _ e),by simp [Kills],
      LinearMap.ext h⟩,fun ⟨b,_,_,h⟩ => ⟨b,LinearMap.congr_fun h⟩⟩

namespace QuotientBy
variable (H : QuotientBy q S π)
include H

theorem factor {x : Hom K P T n} (hx : Kills q S x) :
    ∃ f : Hom K P R n, f.comp π.toLinearMap = x := by
  let b : {f : Hom K P T n // π.toLinearMap.ker ≤ f.ker} :=
    ⟨x,fun t ht => (kills_iff.mp hx) t ((H.kernel t).mp ht)⟩
  let e := LinearMap.liftOfSurjective (f := π.toLinearMap) (M₃ := I K P n) H.onto
  exact ⟨e b,congrArg Subtype.val (e.symm_apply_apply b)⟩

theorem kills (x : Hom K P R n) : Kills q S (x.comp π.toLinearMap) :=
  kills_iff.mpr fun t ht => (congrArg x ((H.kernel t).mpr ht)).trans (map_zero x)

theorem cancel {x y : Hom K P R n} (he : x.comp π.toLinearMap = y.comp π.toLinearMap) :
    x = y := by
  apply LinearMap.ext
  intro a
  obtain ⟨t,rfl⟩ := H.onto a
  exact LinearMap.congr_fun he t

theorem closed (x : extCycles K P R n) : Closed q S (x.val.comp π.toLinearMap) :=
  ⟨H.kills _,LinearMap.ext fun a => (mem_extCycles _).mp x.property (π a)⟩

theorem cycle {x : Hom K P T (n+1)} (hx : Closed q S x) :
    ∃ f : extCycles K P R n, f.val.comp π.toLinearMap = x := by
  obtain ⟨f,rfl⟩ := H.factor hx.1
  refine ⟨⟨f,(mem_extCycles _).mpr (fun a => ?_)⟩,rfl⟩
  obtain ⟨t,rfl⟩ := H.onto a
  exact LinearMap.congr_fun hx.2 t

theorem boundary (x : extCycles K P R n) :
    Boundary q S (x.val.comp π.toLinearMap) ↔ x ∈ extBoundaries K P R n := by
  rw [mem_boundary]
  constructor
  · rintro ⟨b,hb,hs,he⟩
    obtain ⟨f,rfl⟩ := H.factor hs
    refine ⟨f,fun e => H.cancel (hb e),by simp [Kills],H.cancel ?_⟩
    exact he
  rintro ⟨b,hb,_,he⟩
  exact ⟨b.comp π.toLinearMap,fun e => by rw [hb e];rfl,H.kills b,
    congrArg (fun t => t.comp π.toLinearMap) he⟩

omit H in
theorem act_pull (t : T) (z : Hom K P R n) :
    (act (π t) z).comp π.toLinearMap = act t (z.comp π.toLinearMap) :=
  LinearMap.ext fun x => (congrArg z (map_mul π t x)).symm

end QuotientBy
end
end CharTwo.Canonical.Ambient
