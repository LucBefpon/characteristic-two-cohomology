import PhaseTwo.ManuscriptPicardLineProper
import CharTwo.CentralFlags
import CharTwo.SymbolBiaction

/-! # Passing the invariant-function criterion to the identity component -/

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

def Epimorphic (S : Subgroup (G.Point K)) : Prop :=
  ∀ a : A, Fixed S a → ∃ c : K, a = algebraMap K A c

theorem right (g x : G.Point K) (a : A) :
    x.eval (G.rightPull g a) = (x*g).eval a := G.regular_right a g x

variable [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]
    {S : Subgroup (G.Point K)}

theorem orbit_finite (hs : G.Closed (S : Set (G.Point K))) (ha : Fixed (neutral S) a) :
    ∃ U : Finset A, ∀ b : A, b ∈ U ↔ ∃ g ∈ S, G.rightPull g a = b := by
  obtain ⟨n,g,hg,hc⟩ := closed_finite_cosets hs
  refine ⟨Finset.univ.image (fun i => G.rightPull (g i) a),fun b => ⟨?_,?_⟩⟩
  · intro hb
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hb
    exact ⟨g i,hg i,he⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨i,x,hx,rfl⟩ := hc u hu
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,test_eq K ?_⟩
  intro t
  change (⟨t⟩ : G.Point K).eval _ = (⟨t⟩ : G.Point K).eval _
  rw [right,right,←mul_assoc,ha _ _ hx]

omit [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A] in
theorem norm_fixed {U : Finset A} (hU : ∀ b, b ∈ U ↔ ∃ g ∈ S, G.rightPull g a = b) :
    Fixed S (∏ b ∈ U, b) := by
  have h (g : G.Point K) (hg : g ∈ S) (b) (hb : b ∈ U) : G.rightPull g b ∈ U := by
    obtain ⟨x,hx,rfl⟩ := (hU _).mp hb
    exact (hU _).mpr ⟨g*x,S.mul_mem hg hx,by rw [rightPull_mul,AlgHom.comp_apply]⟩
  intro x g hg
  rw [map_prod,map_prod]
  refine Finset.prod_bij' (fun b _ => G.rightPull g b) (fun b _ => G.rightPull g⁻¹ b)
    (h _ hg) (h _ (S.inv_mem hg)) ?_ ?_ ?_
  · intro b _
    rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply]
  · intro b _
    rw [← AlgHom.comp_apply,← rightPull_mul,mul_inv_cancel,rightPull_one,AlgHom.id_apply]
  intro b _
  exact (right g x b).symm

theorem Epimorphic.component (h : Epimorphic S) (hs : G.Closed (S : Set (G.Point K))) :
    Epimorphic (neutral S) := by
  intro a ha
  let b := a - algebraMap K A (G.ε a)
  have hb : Fixed (neutral S) b := by
    intro x g hg
    rw [show b = _ from rfl,map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,ha _ _ hg]
  obtain ⟨U,hU⟩ := orbit_finite hs hb
  obtain ⟨c,hc⟩ := h _ (norm_fixed hU)
  have h₁ : b ∈ U := (hU b).mpr ⟨1,S.one_mem,by rw [rightPull_one,AlgHom.id_apply]⟩
  have hz : G.ε b = 0 := by
    rw [show b = _ from rfl,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hc' : c = 0 := by
    have hh := congrArg G.ε hc
    rw [map_prod,AlgHom.commutes,Algebra.algebraMap_self_apply,Finset.prod_eq_zero h₁ hz] at hh
    exact hh.symm
  rw [hc',map_zero] at hc
  obtain ⟨u,hu,hu'⟩ := Finset.prod_eq_zero_iff.mp hc
  obtain ⟨g,_,rfl⟩ := (hU u).mp hu
  have he := congrArg (G.rightPull g⁻¹) hu'
  rw [←AlgHom.comp_apply,←rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply,map_zero] at he
  exact ⟨G.ε a,sub_eq_zero.mp he⟩

theorem subgroup (p : ℕ) [Fact p.Prime] [CharP K p] (G : AffineGroup K A) :
    ∃ S : Subgroup (G.Point K), G.SolvableConnected S ∧ Epimorphic S := by
  obtain ⟨V,_,_,ρ,D,d⟩ := G.lineOrbit_exists
  obtain ⟨v,hv,hn⟩ := d.cone.nonempty
  have hs := d.regular.line_closed hn
  exact ⟨_,neutral_solvable hs (d.solvable _ hv hn),
    Epimorphic.component (fun _ => epimorphic v d p hv hn) hs⟩

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
