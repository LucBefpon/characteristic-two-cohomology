import PhaseTwo.ManuscriptPicardLineDense
import PhaseTwo.BranchDimension

/-!
# A parametrized irreducible family of maximal dimension

Products of irreducible parametrized families remain irreducible and
parametrized. Enlarging one of maximal dimension preserves the vanishing ideal.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

open scoped Pointwise commutatorElement
variable {S : Subgroup (G.Point K)} {U T : Set (G.Point K)}

structure FamilyIn (S : Subgroup (G.Point K)) (U : Set (G.Point K)) : Prop where
  contains : 1 ∈ U
  inside : U ⊆ S
  regular : Parametrized U
  prime : (vanishIdeal U).IsPrime

theorem FamilyIn.one (S : Subgroup (G.Point K)) : FamilyIn S {1} where
  contains := rfl
  inside := Set.singleton_subset_iff.mpr S.one_mem
  regular := Parametrized.one _
  prime := by
    have hh : vanishIdeal ({1} : Set (G.Point K)) = RingHom.ker (1 : G.Point K).eval := by
      ext a
      change (∀ x ∈ ({1} : Set (G.Point K)), x.eval a = 0) ↔ _
      simp [RingHom.mem_ker]
    rw [hh]
    exact RingHom.ker_isPrime _

theorem FamilyIn.mul (hU : FamilyIn S U) (hT : FamilyIn S T) : FamilyIn S (U*T) where
  contains := ⟨1,hU.contains,1,hT.contains,mul_one _⟩
  inside := by rintro _ ⟨x,hx,y,hy,rfl⟩;exact S.mul_mem (hU.inside hx) (hT.inside hy)
  regular := hU.regular.mul hT.regular
  prime := by
    refine ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
    · intro h
      exact one_ne_zero ((map_one _).symm.trans
        (h 1 ⟨1,hU.contains,1,hT.contains,mul_one _⟩))
    intro a b h
    by_cases ha : a ∈ vanishIdeal (U*T)
    · exact Or.inl ha
    right
    obtain ⟨x,hx,y,hy,he⟩ : ∃ x ∈ U, ∃ y ∈ T, (x*y).eval a ≠ 0 := by
      by_contra! hn
      exact ha (by rintro _ ⟨x,hx,y,hy,rfl⟩;exact hn _ hx _ hy)
    rintro _ ⟨s,hs,t,ht,rfl⟩
    have hh : G.rightPull y a * G.rightPull t b ∈ vanishIdeal U := by
      intro z hz
      have hz' : G.regularL z⁻¹ a * G.regularL z⁻¹ b ∈ vanishIdeal T := by
        intro w hw
        rw [map_mul,left,left,inv_inv,← map_mul]
        exact h _ ⟨z,hz,w,hw,rfl⟩
      rw [map_mul,right,right]
      rcases hT.prime.mem_or_mem hz' with hu|hv
      · have h := hu y hy
        rw [left,inv_inv] at h
        rw [h,zero_mul]
      have h := hv t ht
      rw [left,inv_inv] at h
      rw [h,mul_zero]
    rcases hU.prime.mem_or_mem hh with hu|hv
    · exact (he ((right _ _ _).symm.trans (hu x hx))).elim
    exact (right _ _ _).symm.trans (hv s hs)

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

omit [IsDomain A] [IsAlgClosed K] in
theorem family_same (hT : FamilyIn S T) (h : U ⊆ T)
    (hd : ringKrullDim (A ⧸ vanishIdeal T) ≤ ringKrullDim (A ⧸ vanishIdeal U)) :
    vanishIdeal U ≤ vanishIdeal T := by
  have he : vanishIdeal T ≤ vanishIdeal U := fun _ ha x hx => ha _ (h hx)
  let := hT.prime
  let f := Ideal.Quotient.factorₐ K he
  have hi : Function.Injective f := by
    by_contra hh
    exact hd.not_gt (Branch.dim_drop (f := f) (Ideal.Quotient.factor_surjective he) hh)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hi ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm)

omit [IsAlgClosed K] in
theorem maximal_family (S : Subgroup (G.Point K)) :
    ∃ U, FamilyIn S U ∧ ∀ T, FamilyIn S T → U ⊆ T → vanishIdeal U ≤ vanishIdeal T := by
  let P (n : ℕ) := ∃ T, FamilyIn S T ∧ ringKrullDim (A ⧸ vanishIdeal T) = ↑n
  obtain ⟨n,hn⟩ := Local.affine_dim K A
  have dim (T) (hT : FamilyIn S T) :
      ∃ m ≤ n, ringKrullDim (A ⧸ vanishIdeal T) = ↑m := by
    let := hT.prime
    obtain ⟨m,hm⟩ := Local.affine_dim K (A ⧸ vanishIdeal T)
    have hl := ringKrullDim_quotient_le (vanishIdeal T)
    rw [hn,hm] at hl
    exact ⟨m,by exact_mod_cast hl,hm⟩
  obtain ⟨m,hm,h₁⟩ := dim _ (FamilyIn.one S)
  obtain ⟨U,hU,hd⟩ := Nat.findGreatest_spec hm (show P m from ⟨_,FamilyIn.one S,h₁⟩)
  refine ⟨U,hU,fun T hT h => family_same hT h ?_⟩
  obtain ⟨k,hk,he⟩ := dim T hT
  rw [hd,he]
  exact Nat.cast_le.mpr (Nat.le_findGreatest hk (show P k from ⟨T,hT,he⟩))

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
