import PhaseTwo.CoverRigid

/-!
# Creating an étale lift from compatible specializations

Choose simultaneous representatives for the images of the generators.
The finitely generated ideal of relation errors is nilpotent. Correct
the resulting map once by the infinitesimal lifting property.
-/
namespace PhaseTwo.CoverField
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L R B D : Type} [Field L] [CommRing R] [Algebra L R]
    [CommRing B] [Algebra L B] [CommRing D] [Algebra L D] {f : R →ₐ[L] B}

theorem map_from_relations {n : ℕ} [Algebra R B]
    (f : R →ₐ[L] B) (hf : ∀ r, algebraMap R B r = f r)
    (p : MvPolynomial (Fin n) R →ₐ[R] B) (hs : Function.Surjective p)
    (a : R →ₐ[L] D) (g : MvPolynomial (Fin n) R →+* D)
    (hc : ∀ r, g (C r) = a r) (hk : RingHom.ker p.toRingHom ≤ RingHom.ker g) :
    ∃ v : B →ₐ[L] D, v.comp f = a ∧ ∀ z, v (p z) = g z := by
  let u := RingHom.liftOfSurjective p.toRingHom hs ⟨g,hk⟩
  have hu (z) : u (p z) = g z := RingHom.liftOfSurjective_comp_apply p.toRingHom hs ⟨g,hk⟩ z
  have ha (r) : u (f r) = a r := by
    have e : p (C r) = f r := (p.commutes r).trans (hf r)
    rw [← e,hu,hc]
  let v : B →ₐ[L] D := { u with
    commutes' := fun c => by
      change u (algebraMap L B c) = _
      rw [← f.commutes,ha,a.commutes] }
  exact ⟨v,AlgHom.ext ha,hu⟩

theorem patch (hp : Etale.Certificate f) (a : R →ₐ[L] D)
    {ι : Type} (q : ι → D →+* B) (t : ι → B →+* B)
    (hc : ∀ i r, q i (a r) = t i (f r))
    (hn : ∀ x, (∀ i, q i x = 0) → IsNilpotent x)
    (hv : ∀ b, ∃ x, ∀ i, q i x = t i b) :
    ∃ u : B →ₐ[L] D, u.comp f = a ∧ ∀ i b, q i (u b) = t i b := by
  let := f.toRingHom.toAlgebra
  let : Algebra.FinitePresentation R B := hp.presentation
  obtain ⟨n,p,hs,hg⟩ := Algebra.FinitePresentation.out (R := R) (A := B)
  choose y hy using fun j : Fin n => hv (p (X j))
  let g := eval₂Hom a.toRingHom y
  let I := Ideal.map g (RingHom.ker p.toRingHom)
  have hq (i : ι) : (q i).comp g = (t i).comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have e : p (C r) = f r := p.commutes r
      change q i (g (C r)) = t i (p (C r))
      rw [e,← hc]
      exact congrArg (q i) (eval₂Hom_C _ _ _)
    intro j
    change q i (eval₂Hom _ _ (X j)) = t i (p (X j))
    rw [eval₂Hom_X',hy]
  have hi (i) : I ≤ RingHom.ker (q i) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro z hz
    change ((q i).comp g) z = 0
    rw [hq,RingHom.comp_apply,RingHom.mem_ker.mp hz,map_zero]
  have hnil : IsNilpotent I := nil_ideal (Ideal.FG.map hg g) (fun x hx =>
    mem_nilradical.mpr (hn _ (fun i => hi i hx)))
  let w := Ideal.Quotient.mkₐ L I
  have hw : RingHom.ker w = I := Ideal.Quotient.mkₐ_ker L I
  obtain ⟨v,hv',he⟩ := map_from_relations f (fun _ => rfl) p hs (w.comp a)
    (w.toRingHom.comp g) (fun r => congrArg w (eval₂Hom_C _ _ r))
    (fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g hz))
  obtain ⟨u,⟨hu,hu'⟩,_⟩ := hp.lifts (z := w) (Ideal.Quotient.mkₐ_surjective L I)
    (hw.symm ▸ hnil) a v hv'.symm
  refine ⟨u,hu',fun i b => ?_⟩
  obtain ⟨z,rfl⟩ := hs b
  have hm : u (p z) - g z ∈ I := Ideal.Quotient.eq.mp
    ((DFunLike.congr_fun hu (p z)).trans (he z))
  have e := RingHom.mem_ker.mp (hi i hm)
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (DFunLike.congr_fun (hq i) z)

end
end PhaseTwo.CoverField
