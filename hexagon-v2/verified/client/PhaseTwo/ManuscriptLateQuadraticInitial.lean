import PhaseTwo.ManuscriptLateReduced
import AstraSprint.NormalCone
import CharTwo.AdicAction

/-! # Theorem 12.6, quadratic initial forms at the identity

Every degree-two initial form of a member of the original group ideal
belongs to the original Lie ideal. If the group ideal is radical this
accounts for the whole quadratic piece of the tangent cone ideal.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Highest MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

private def quadraticIdeal (s : G.Smooth) : Ideal A where
  carrier := {a | ∃ q ∈ G.polyD.equations, G.IsInitial s 2 a q}
  zero_mem' := ⟨0,Ideal.zero_mem _,Ideal.zero_mem _,(G.initial_zero_iff s _).mpr (Ideal.zero_mem _)⟩
  add_mem' := by
    rintro a b ⟨p,hp,ha⟩ ⟨q,hq,hb⟩
    exact ⟨p+q,Ideal.add_mem _ hp hq,ha.add hb⟩
  smul_mem' := by
    rintro a b ⟨q,hq,hb⟩
    have h : a ∈ G.m^0 := by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    have ha : G.IsInitial s 0 a (G.initial s a h) := ⟨h,rfl⟩
    exact ⟨_,Ideal.mul_mem_left _ _ hq,ha.mul hb⟩

theorem quadratic_initial (s : G.Smooth) {a : A} (ha : a ∈ Inversion.equations G.σ) :
    G.initial s a (raw_group_order G ha) ∈ G.polyD.equations := by
  have hs : Inversion.equations G.σ ≤ quadraticIdeal (G := G) s := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,rfl⟩
    have hb : G.centered b ∈ G.m^1 := by rw [pow_one]; exact G.centered_mem b
    have he : b - G.σ b = G.centered b + G.σ (G.centered b) := by
      let := G.coordinate_char
      rw [← CharTwo.sub_eq_add (G.centered b),G.centered_apply,map_sub,G.σ.commutes]
      abel
    change b - G.σ b ∈ quadraticIdeal (G := G) s
    rw [he]
    exact ⟨_,Ideal.subset_span ⟨G.initial s _ hb,rfl⟩,G.inversion_raises hb,(G.inversion_d s hb).symm⟩
  obtain ⟨q,hq,_,he⟩ := hs ha
  exact he.symm ▸ hq

theorem quadratic_initial_iff (s : G.Smooth) (h : IsReduced (A ⧸ Inversion.equations G.σ))
    {q : G.Q} (hq : q.IsHomogeneous 2) :
    q ∈ involutionInitialIdeal G s ↔ q ∈ G.polyD.equations := by
  refine ⟨fun hq' => ?_,fun hq' => polyD_equations_le_involutionInitialIdeal G s hq'⟩
  have hm : q ∈ homogeneousSubmodule G.Index K 2 := (mem_homogeneousSubmodule _ _).mpr hq
  obtain ⟨a,ha,ht⟩ := (mem_grade K (adic G.m)).mp (G.fromPolynomial_grade hm)
  have he : G.initial s a ha = q := by
    change G.adicIso s (term (adic G.m) 2 a ha) = _
    rw [ht,G.adicIso_fromPolynomial]
  rw [← ker_tangentConeMap] at hq'
  change tangentConeMap G q = 0 at hq'
  rw [← he,tangentConeMap_initial G s ha,term_eq_zero_iff] at hq'
  have hmap : Inversion.restrict G.σ a ∈
      Ideal.map (Inversion.restrict G.σ).toRingHom (G.m ^ (2+1)) := by
    change Inversion.restrict G.σ a ∈ involutionMaximal G ^ (2+1) at hq'
    rwa [involutionMaximal,← Ideal.map_pow] at hq'
  obtain ⟨b,hb,hab⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (Inversion.restrict_surjective G.σ)).mp hmap
  have hker : a - b ∈ Inversion.equations G.σ := by
    have hh : a - b ∈ (Inversion.equations G.σ).radical := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Inversion.restrict G.σ (a-b) = 0
      rw [map_sub,hab,sub_self]
    obtain ⟨n,hn⟩ := hh
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  have hinit : G.initial s (a-b) (raw_group_order G hker) = G.initial s a ha := by
    apply congrArg (G.adicIso s)
    apply (term_eq_iff (adic G.m) _ ha).mpr
    rw [sub_sub_cancel_left]
    exact neg_mem hb
  rw [← he,← hinit]
  exact quadratic_initial (G := G) s hker

theorem nonreduced_group_of_quad [IsAlgClosed K] (red : G.Reductive)
    (hn : IsIntegrallyClosed G.Cone) {q : G.Q} (hq : q.IsHomogeneous 2)
    (hv : q ∈ G.polyD.equations.radical) (ho : q ∉ G.polyD.equations) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  intro h
  apply ho
  rw [← quadratic_initial_iff red.smooth h hq,AstraSprint.initial_eq_radical_of_normal red hn]
  exact hv

end
end PhaseTwo.ManuscriptLate
