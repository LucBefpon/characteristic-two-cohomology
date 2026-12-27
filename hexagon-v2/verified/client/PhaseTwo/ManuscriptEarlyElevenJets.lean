import PhaseTwo.ManuscriptEarlyElevenRange

/-! # Integrating a root tangent in the given smooth parabolic -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Symbol.Jets
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

variable {n : ℕ} {q : ℕ → A →ₗ[K] K}

omit [Algebra.FiniteType K A] in
theorem liftJet (hi : ι.ClosedImmersion) (sm : P.Smooth) (hn : 0 < n)
    (h : SubgroupJet (ι.point (R := K)).range n q) :
    ∃ f : ℕ → A →ₗ[K] K, SubgroupJet (ι.point (R := K)).range (n+1) f ∧
      ∀ i, i < n → f i = q i := by
  have hv := ι.ker_eq_vanish (P.separating_of_smooth sm)
  have hmem : h.atField K ∈ (ι.point (R := Trunc K n)).range := by
    rw [hi.points,hv]
    exact fun _ ha => h.atField_in K _ ha
  obtain ⟨u,hu⟩ := hmem
  obtain ⟨f,hf⟩ := sm (truncate K n) (truncate_surjective n) (truncate_kernel hn) u.eval
  let p := f.comp ι.pull
  let z (i : ℕ) := (read K K (n+1) i).comp p.toLinearMap
  have hz (i : ℕ) (hi' : i < n) : z i = q i := by
    apply LinearMap.ext
    intro x
    change read K K (n+1) i (f (ι.pull x)) = q i x
    rw [← read_truncate hi',← AlgHom.comp_apply,hf,← Hom.point_eval,hu,h.read_atField K i hi',
      Algebra.algebraMap_self_apply]
  refine ⟨z,⟨fun x => by rw [hz 0 hn,h.zero],?_,?_,?_⟩,hz⟩
  · intro i hi'
    change read K K (n+1) i (p 1) = _
    rw [map_one,read_one hi']
  · intro i hi' a b
    change read K K (n+1) i (p (a*b)) = _
    rw [map_mul,read_mul hi']
    rfl
  · intro i _ x hx
    have hh : ι.pull x = 0 := by
      change x ∈ Hull.ideal (ι.point (R := K)).range at hx
      rw [← hv] at hx
      exact hx
    change read K K (n+1) i (f (ι.pull x)) = _
    rw [hh,map_zero,map_zero]

omit [Algebra.FiniteType K A] in
theorem liftWeight (d : F.Data) (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.T.τ.range ≤ (ι.point (R := K)).range)
    (hn : 0 < n) (hq : SubgroupJet (ι.point (R := K)).range n q) (hw : F.JetWeight a n q) :
    ∃ f : ℕ → A →ₗ[K] K, SubgroupJet (ι.point (R := K)).range (n+1) f ∧
      F.JetWeight a (n+1) f ∧ ∀ i, i < n → f i = q i := by
  obtain ⟨f,hf,hl⟩ := liftJet hi sm hn hq
  have hw' : F.JetWeight a n f := by
    intro i hi' t x
    rw [hl i hi',hw i hi']
  exact ⟨_,d.projectJet_jet hb hf hw' hn,d.projectJet_weight _ _ _,d.projectJet_eq hw hl⟩

end
end PhaseTwo.Manuscript.Parabolic
