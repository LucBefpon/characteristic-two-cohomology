import PhaseTwo.MultiplicityLocalPowers
import CharTwo.Intersection

/-!
# Separation of lifts near the marked point

The equalizer on the base is affine. On that equalizer the two
lifts agree to every order at the marked point, so a single Krull
intersection factor makes them agree on a principal neighborhood.
-/
namespace PhaseTwo.Branch
open CharTwo PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {C : Type} [CommRing C] [Algebra K C] {f : R →ₐ[K] B} {u : B →ₐ[K] K}

theorem separate [Algebra.FiniteType K C] (hf : JetAt f u) (w : C →ₐ[K] K)
    (l r : B →ₐ[K] C) (hl : w.comp l = u) (hr : w.comp r = u) :
    ∃ t : C, w t ≠ 0 ∧ ∀ v : C →ₐ[K] K, v t ≠ 0 →
      (v.comp l).comp f = (v.comp r).comp f → v.comp l = v.comp r := by
  let I := Ideal.span (Set.range (fun a => l (f a) - r (f a)))
  let q := Ideal.Quotient.mkₐ K I
  have lift (v : C →ₐ[K] K) (he : (v.comp l).comp f = (v.comp r).comp f) :
      ∃ z : C ⧸ I →ₐ[K] K, z.comp q = v := by
    have hk : I ≤ RingHom.ker v := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun he a
    exact ⟨Ideal.Quotient.liftₐ I v hk,rfl⟩
  obtain ⟨z,hz⟩ := lift w (by rw [hl,hr])
  have he : (q.comp l).comp f = (q.comp r).comp f := by
    apply AlgHom.ext
    intro a
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨a,rfl⟩)
  have hjet (n : ℕ) :
      (jet z n).comp (q.comp l) = (jet z n).comp (q.comp r) := by
    let a := (jet z n).comp ((q.comp r).comp f)
    have hz' : (residue z n).comp a = u.comp f := by
      change ((z.comp q).comp r).comp f = _
      rw [hz,hr]
    obtain ⟨_,_,h⟩ := hf _ (residue z n) (residue_nil z n) a hz'
    refine (h _ ⟨?_,?_⟩).trans (h _ ⟨?_,rfl⟩).symm
    · change (z.comp q).comp l = _
      rw [hz,hl]
    · rw [AlgHom.comp_assoc,he]
    · change (z.comp q).comp r = _
      rw [hz,hr]
  let := Algebra.FiniteType.isNoetherianRing K (C ⧸ I)
  obtain ⟨e,he',hk⟩ := krull_intersection_factor (RingHom.ker z)
  obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective K I (1-e)
  have hw : w t = 1 := by
    rw [← hz,AlgHom.comp_apply,show q t = 1-e from ht,map_sub,map_one,
      RingHom.mem_ker.mp he',sub_zero]
  refine ⟨t,hw.symm ▸ one_ne_zero,?_⟩
  intro v hv hev
  obtain ⟨y,hy⟩ := lift v hev
  apply AlgHom.ext
  intro b
  have hk' : e * (q (l b)-q (r b)) = q (l b)-q (r b) := by
    apply hk
    intro n
    cases n with
    | zero => simp
    | succ n => exact (jet_eq z n _ _).mp (DFunLike.congr_fun (hjet n) b)
  have hzero : q t * (q (l b)-q (r b)) = 0 := by
    rw [show q t = 1-e from ht,sub_mul,one_mul,hk',sub_self]
  have hval := congrArg y hzero
  rw [map_mul,map_sub,map_zero] at hval
  rw [← hy] at hv ⊢
  exact sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left hv)

theorem diagonal [Algebra.FiniteType K B] (hf : JetAt f u) (σ : B →ₐ[K] B)
    (hσ : u.comp σ = u) : ∃ t : B, u t ≠ 0 ∧ ∀ v : B →ₐ[K] K, v t ≠ 0 →
      (v.comp σ).comp f = v.comp f → v.comp σ = v :=
  separate hf u σ (AlgHom.id K B) hσ rfl

end
end PhaseTwo.Branch

