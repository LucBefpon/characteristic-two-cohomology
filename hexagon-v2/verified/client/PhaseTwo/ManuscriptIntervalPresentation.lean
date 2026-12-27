import PhaseTwo.ManuscriptIntervalSingle

/-! # Corollary 9.4. Simultaneous presentations of the ambient and closed models -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

/-- A surjective étale chart on single principal opens, and its actual base change
along the inclusion of the closed subscheme, with the same marked point. -/
def Principal (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K) : Prop :=
  ∃ (a : A) (d : S) (v : Localization.Away (q d) →ₐ[K] K)
      (F : Localization.Away a →ₐ[K] Localization.Away d)
      (H : Localization.Away (p a) →ₐ[K] Localization.Away (q d)),
    x (p a) ≠ 0 ∧ y (q d) ≠ 0 ∧ v.comp (loc K (q d)) = y ∧
    (v.comp H).comp (loc K (p a)) = x ∧
    Cartesian F (restrictOpen p a) H (restrictOpen q d) ∧
    Certificate F ∧ Fppf F.toRingHom ∧
    (letI := F.toRingHom.toAlgebra; Jacobian (Localization.Away a) (Localization.Away d)) ∧
    Certificate H ∧ Fppf H.toRingHom ∧
    (letI := H.toRingHom.toAlgebra; Jacobian (Localization.Away (p a)) (Localization.Away (q d)))

theorem Diagram.principal [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K S] (h : Diagram p q x y) :
    Principal p q x y := by
  obtain ⟨hp,hq,U,V,_,_,_,_,j,k,r,f,g,v,hj,_,hjk,hf,_,hfg,hx,hy⟩ := h
  obtain ⟨a,d,l,F,hl,hF,⟨b,hb⟩,hc,hs⟩ := basic_extend hf hj (v.comp r)
  obtain ⟨H,sq⟩ := restrict_cartesian hp hq hfg hjk hl hF
  have hm : y.comp q = b.comp (loc K d) := by
    rw [← hy,AlgHom.comp_assoc,hjk.square,← AlgHom.comp_assoc,← hb,AlgHom.comp_assoc,hl]
  obtain ⟨z,hz,hz'⟩ := extend_restrict _ _ hm
  have hm' : (z.comp H).comp (loc K (p a)) = x := by
    apply cancel_quotient hp
    rw [AlgHom.comp_assoc,← restrictOpen_loc,AlgHom.comp_assoc,← AlgHom.comp_assoc H,
      sq.square,← AlgHom.comp_assoc,← AlgHom.comp_assoc,hz,AlgHom.comp_assoc,hF,← AlgHom.comp_assoc,hb,
      AlgHom.comp_assoc,← hfg.square,← AlgHom.comp_assoc,hx]
  let := Algebra.FiniteType.of_surjective p hp
  let := Algebra.FiniteType.of_surjective q hq
  let := loc_type K a
  let := loc_type K d
  let := loc_type K (p a)
  let := loc_type K (q d)
  let := b.toRingHom.domain_nontrivial
  let := z.toRingHom.domain_nontrivial
  have hc' := Lifts.certificate (pullback_lifts hc sq)
  refine ⟨a,d,z,F,H,?_,?_,hz',hm',sq,hc,fppf hc hs,jacobian hc,hc',fppf hc' ?_,jacobian hc'⟩
  · rw [← hm']
    exact ((loc_unit K _).map (z.comp H)).ne_zero
  · rw [← hz']
    exact ((loc_unit K _).map z).ne_zero
  intro w
  obtain ⟨z',hz'⟩ := hs (w.comp (restrictOpen p a))
  obtain ⟨u,⟨hu,_⟩,_⟩ := sq.lift w z' hz'.symm
  exact ⟨u,hu⟩

theorem Principal.schemes (h : Principal p q x y) :
    SchemeModelAt (x.comp p) (y.comp q) ∧ SchemeModelAt x y := by
  obtain ⟨a,d,z,F,H,ha,hd,hz,hm,sq,hc,hf,hj,hc',hf',hj'⟩ := h
  refine ⟨⟨a,d,z.comp (restrictOpen q d),F,ha,hd,?_,?_,hc,hf,hj⟩,
    ⟨p a,q d,z,H,ha,hd,hz,hm,hc',hf',hj'⟩⟩
  · rw [AlgHom.comp_assoc,restrictOpen_loc,← AlgHom.comp_assoc,hz]
  · rw [AlgHom.comp_assoc z,← sq.square,← AlgHom.comp_assoc,AlgHom.comp_assoc,
      restrictOpen_loc,← AlgHom.comp_assoc,hm]

end
end PhaseTwo.ManuscriptInterval
