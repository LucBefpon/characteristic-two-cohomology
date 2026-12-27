import PhaseTwo.ManuscriptIntervalProduct

/-! # Corollary 9.4. Keeping the actual descended invariant chart -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Spectrum
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C R D S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    [CommRing D] [Algebra K D] [CommRing S] [Algebra K S]
    {i : B →ₐ[K] A} {f : A →ₐ[K] C} {j : S →ₐ[K] C} {k : C →ₐ[K] R}
    {g : D →ₐ[K] R} {q : S →ₐ[K] D} {x : C →ₐ[K] K} {v : D →ₐ[K] K}

open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
variable [CharP K 2] [IsAlgClosed K] [IsDomain A] [IsDomain B] [IsDomain C] [IsDomain D]
    [IsDomain R] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C]
open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge

variable {d : R} {k : C →ₐ[K] Localization.Away d} {y : R →ₐ[K] K}

theorem descend_graph
    (hb : StronglyFRegular B)
    (hi : Function.Injective i) (hi' : Local.Squares i.toRingHom)
    (hf : Function.Injective f) (hj : JetAt f x)
    (hk : Function.Injective k) (hk' : Local.Squares k.toRingHom)
    (hg : Function.Injective g) (hg' : Local.Squares g.toRingHom)
    (hc : ∀ b, k (f (i b)) ∈ ((loc K d).comp g).range)
    (hd : IsUnit (y d)) (hx : (awayLiftAlgHom y hd).comp k = x)
    (hdeg :
      letI := IsLocalization.Away.isDomain (Localization.Away d)
        (show d ≠ 0 from fun h => hd.ne_zero (by rw [h,map_zero]))
      Degree.degree i.toRingHom hi * Degree.degree k.toRingHom hk ≤
        Degree.degree g.toRingHom hg) :
    ∃ ψ : B →ₐ[K] D, ((loc K d).comp g).comp ψ = k.comp (f.comp i) ∧
      (y.comp g).comp ψ = x.comp (f.comp i) ∧ JetAt ψ (y.comp g) := by
  have hd' : d ≠ 0 := fun h => hd.ne_zero (by rw [h,map_zero])
  obtain ⟨b,hb'⟩ := hg' d
  change g b = d^2 at hb'
  have hne : b ≠ 0 := fun h => pow_ne_zero 2 hd' (hb'.symm.trans (by rw [h,map_zero]))
  let := IsLocalization.Away.isDomain (Localization.Away d) hd'
  let := IsLocalization.Away.isDomain (Localization.Away b) hne
  obtain ⟨l,hl,hs,hinj,he⟩ := InvariantJet.localize hg hg' hd' hb'
  let w := awayLiftAlgHom y hd
  have hw : w.comp (loc K d) = y := loc_eval hd
  let v := w.comp l
  have hl' : v.comp (loc K b) = y.comp g := by
    rw [show v = _ from rfl,AlgHom.comp_assoc,hl,← AlgHom.comp_assoc,hw]
  have h₁ (a : B) : k (f (i a)) ∈ l.range := by
    obtain ⟨u,hu⟩ := hc a
    exact ⟨loc K b u,(DFunLike.congr_fun hl u).trans hu⟩
  have h₂ (c : C) (a : Localization.Away b) (hc : k c = l a) : x c = v a :=
    (DFunLike.congr_fun hx.symm c).trans (congrArg w hc)
  obtain ⟨φ,hgφ,hφ,hjet⟩ := criterion hf hb hi hi' hj hk hk' hinj hs h₁ h₂
    (he.symm ▸ hdeg)
  let a := (loc K d).comp g
  have ha : Function.Injective a := (Toral.loc_inj K d).comp hg
  let e := AlgEquiv.ofInjective a ha
  let b' := (k.comp (f.comp i)).codRestrict a.range hc
  let ψ := e.symm.toAlgHom.comp b'
  have hψ : a.comp ψ = k.comp (f.comp i) :=
    AlgHom.ext fun u => congrArg Subtype.val (e.apply_symm_apply (b' u))
  have hlψ : (loc K b).comp ψ = φ := by
    apply AlgHom.ext
    intro u
    apply hinj
    exact DFunLike.congr_fun (show l.comp ((loc K b).comp ψ) = l.comp φ by
      rw [← AlgHom.comp_assoc,hl,hgφ];exact hψ) u
  refine ⟨ψ,hψ,?_,?_⟩
  · rw [← hl',AlgHom.comp_assoc,hlψ,hφ]
  rw [← hl']
  exact jet_descend (by rwa [hlψ]) (loc_jet _)

end
end PhaseTwo.ManuscriptInterval
