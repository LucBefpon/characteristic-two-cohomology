import PhaseTwo.ManuscriptPicardLineProducts

/-! # From density of a normal subgroup to generation in a perfect group -/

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

variable {S : Subgroup (G.Point K)} {U : Set (G.Point K)}

def Moves (U : Set (G.Point K)) (g : G.Point K) : Prop :=
  ∀ a ∈ vanishIdeal U, ∀ u ∈ U, (g*u).eval a = 0

theorem Moves.mul {g k : G.Point K} (hg : Moves U g) (hk : Moves U k) : Moves U (g*k) := by
  intro a ha u hu
  have hh : G.regularL g⁻¹ a ∈ vanishIdeal U := by
    intro x hx
    rw [left,inv_inv]
    exact hg _ ha x hx
  have he := hk _ hh _ hu
  rwa [left,inv_inv,←mul_assoc] at he

def movers (U : Set (G.Point K)) : Subgroup (G.Point K) where
  carrier := {g | Moves U g ∧ Moves U g⁻¹}
  one_mem' := by
    have he : Moves U 1 := fun a ha u hu => by rw [one_mul]; exact ha _ hu
    exact ⟨he,by rw [inv_one];exact he⟩
  mul_mem' := by
    intro g k hg hk
    exact ⟨hg.1.mul hk.1,by rw [mul_inv_rev];exact hk.2.mul hg.2⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv];exact hg.1⟩

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

theorem conjugate_family [S.Normal] (x : G.Point K) (hx : x ∈ S) :
    FamilyIn S (Set.range fun g : G.Point K => ⁅g,x⁆) := by
  let z := ⁅G.generic,base A x⁆
  have he (g : G.Point K) : Point.extend g.eval z = ⁅g,x⁆ := by
    rw [show z = _ from rfl,map_commutatorElement,extend_generic,extend_base]
    rfl
  constructor
  · exact ⟨1,by simp [commutatorElement_def]⟩
  · rintro _ ⟨g,rfl⟩
    dsimp only
    rw [commutatorElement_def]
    exact S.mul_mem (Subgroup.Normal.conj_mem _ hx _) (S.inv_mem hx)
  · refine ⟨A,inferInstance,inferInstance,inferInstance,z,fun g => ⟨?_,?_⟩⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b.eval,he b⟩
    rintro ⟨f,rfl⟩
    exact ⟨⟨f⟩,(he ⟨f⟩).symm⟩
  have hk : vanishIdeal (Set.range fun g : G.Point K => ⁅g,x⁆) = RingHom.ker z.eval := by
    ext a
    rw [RingHom.mem_ker]
    constructor
    · intro ha
      exact test_zero K (fun t => by
        change (Point.extend (⟨t⟩ : G.Point K).eval z).eval a = 0
        rw [he]
        exact ha _ ⟨_,rfl⟩)
    intro ha
    rintro _ ⟨u,rfl⟩
    dsimp only
    rw [←he,Point.extend_eval,ha,map_zero]
  rw [hk]
  exact RingHom.ker_isPrime _

theorem generate [S.Normal] (hp : _root_.commutator (G.Point K) = ⊤)
    (hc : G.Connected (Set.univ : Set (G.Point K)))
    (hd : ∀ a : A, (∀ x ∈ S, x.eval a = 0) → a = 0) : S = ⊤ := by
  obtain ⟨U,hU,hmax⟩ := maximal_family S
  have hm (g x : G.Point K) : Moves U ⁅g,x⁆ := by
    intro a ha u hu
    let z := ⁅base A g,G.generic⁆ * base A u
    have he (y : G.Point K) : y.eval (z.eval a) = (⁅g,y⁆*u).eval a := by
      rw [← Point.extend_eval]
      simp only [z,map_mul,map_commutatorElement,extend_base,extend_generic]
      rfl
    rw [← he]
    suffices z.eval a = 0 by rw [this,map_zero]
    apply hd
    intro y hy
    rw [he]
    have ht := conjugate_family y hy
    have hl := hmax _ (ht.mul hU) (fun b hb => ⟨1,ht.contains,b,hb,one_mul _⟩)
    exact hl ha _ ⟨_,⟨g,rfl⟩,_,hu,rfl⟩
  have htop : _root_.commutator (G.Point K) ≤ movers U := by
    apply Subgroup.commutator_le.mpr
    exact fun g _ x _ => ⟨hm _ _,by rw [commutatorElement_inv];exact hm _ _⟩
  rw [hp] at htop
  apply top_unique
  intro g hg
  have hh (a : A) : (∀ x ∈ U, x.eval a = 0) ↔ ∀ x ∈ (⊤ : Subgroup (G.Point K)), x.eval a = 0 := by
    refine ⟨fun ha x hx => ?_,fun ha x _ => ha x (Subgroup.mem_top _)⟩
    simpa only [mul_one] using (htop hx).1 a ha 1 hU.contains
  obtain ⟨x,hx,y,hy,rfl⟩ := hU.regular.translate (B := ⊤) hc hh hg
  exact (S.mul_mem_cancel_right (hU.inside hy)).mp (hU.inside hx)

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
