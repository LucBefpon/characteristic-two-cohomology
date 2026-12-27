import PhaseTwo.ManuscriptPicardGenerated

/-!
# Perfectness through a finite covering

The commutator subgroup upstairs is dense by finite index and irreducibility.
A maximal parametrized family of commutators then supplies generation.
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
variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A] {M : Type} [Group M]

theorem finite_cosets (f : G.Point K →* M) (hs : Function.Surjective f) (hf : Finite f.ker)
    (hp : _root_.commutator M = ⊤) (a : A)
    (ha : ∀ g ∈ _root_.commutator (G.Point K), g.eval a = 0) : a = 0 := by
  let S := _root_.commutator (G.Point K)
  have ht : S.map f = ⊤ := by
    change Subgroup.map f ⁅(⊤ : Subgroup (G.Point K)),⊤⁆ = _
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
    exact hp
  let := Fintype.ofFinite f.ker
  have h : ∏ k : f.ker, G.rightPull k.val a = 0 := by
    apply test_zero K
    intro x
    let g : G.Point K := ⟨x⟩
    obtain ⟨y,hy,he⟩ := (show f g ∈ S.map f by rw [ht];trivial)
    let k : f.ker := ⟨g⁻¹*y,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    change g.eval (G.rightPull k.val a) = 0
    rw [right,show g * k.val = y by exact mul_inv_cancel_left g y]
    exact ha _ hy
  obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp h
  apply test_zero K
  intro x
  let g : G.Point K := ⟨x⟩
  simpa only [right,inv_mul_cancel_right,map_zero] using
    congrArg (g*k.val⁻¹).eval hk

theorem perfect_finite (f : G.Point K →* M) (hs : Function.Surjective f) (hf : Finite f.ker)
    (hp : _root_.commutator M = ⊤) (hc : G.Connected (Set.univ : Set (G.Point K))) :
    _root_.commutator (G.Point K) = ⊤ := by
  let S := _root_.commutator (G.Point K)
  obtain ⟨U,hU,hmax⟩ := maximal_family S
  have hm (g x : G.Point K) : Moves U ⁅g,x⁆ := by
    intro a ha u hu
    have hF := conjugate_family x (Subgroup.mem_top _)
    have ht : FamilyIn S (Set.range fun g : G.Point K => ⁅g,x⁆) := by
      refine ⟨hF.contains,?_,hF.regular,hF.prime⟩
      rintro _ ⟨y,rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hmax _ (ht.mul hU) (fun b hb => ⟨1,ht.contains,b,hb,one_mul _⟩) ha _
      ⟨_,⟨g,rfl⟩,_,hu,rfl⟩
  have hs' : S ≤ movers U := by
    apply Subgroup.commutator_le.mpr
    exact fun g _ x _ => ⟨hm _ _,by rw [commutatorElement_inv];exact hm _ _⟩
  have hd (a : A) (ha : ∀ u ∈ U,u.eval a = 0) : a = 0 := by
    apply finite_cosets f hs hf hp
    intro x hx
    simpa only [mul_one] using (hs' hx).1 a ha 1 hU.contains
  have hh (a : A) : (∀ x ∈ U, x.eval a = 0) ↔ ∀ x ∈ (⊤ : Subgroup (G.Point K)), x.eval a = 0 :=
    ⟨fun ha x _ => by rw [hd _ ha,map_zero],fun ha x _ => ha x (Subgroup.mem_top _)⟩
  apply top_unique
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := hU.regular.translate (B := ⊤) hc hh hg
  exact (S.mul_mem_cancel_right (hU.inside hy)).mp (hU.inside hx)

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
