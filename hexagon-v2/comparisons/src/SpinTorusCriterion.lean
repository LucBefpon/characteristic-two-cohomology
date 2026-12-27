import SpinRankBridge
import PhaseTwo.CoverAscentSplit

/-!
# A self-centralizing diagonal torus and commutator words imply both source hypotheses
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ}

open DerivedCover

structure DiagonalTest (f : G.SplitMap n) : Prop where
  read : ∀ i : Fin n, ∃ a : A, ∀ t, (f.hom K t).eval a = (t i : K)
  central : ∀ x : G.Point K, (∀ t, f.hom K t * x = x * f.hom K t) → x ∈ (f.hom K).range
  word : ∀ (T : Type) [CommRing T] [Algebra K T] (t : Fin n → Tˣ),
    f.hom T t ∈ _root_.commutator (G.Point T)

namespace DiagonalTest
variable {f : G.SplitMap n} (h : DiagonalTest f)
include h

theorem central_eq :
    Subgroup.centralizer ((f.hom K).range : Set (G.Point K)) = (f.hom K).range := by
  apply le_antisymm
  · intro x hx
    exact h.central x (fun t => Subgroup.mem_centralizer_iff.mp hx _ ⟨t,rfl⟩)
  rintro _ ⟨s,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨t,rfl⟩
  rw [← map_mul,← map_mul,mul_comm]

def torus (h : DiagonalTest f) : G.Torus n where
  τ := f.hom K
  regular := f.regular
  coordinates := h.read
  closed := h.central_eq ▸ Hull.centralizer_closed ((f.hom K).range : Set (G.Point K))

theorem maximal : h.torus.Maximal := by
  intro r T ht
  apply le_antisymm _ ht
  rintro _ ⟨s,rfl⟩
  apply h.central
  intro t
  obtain ⟨u,hu⟩ := ht (show f.hom K t ∈ h.torus.τ.range from ⟨t,rfl⟩)
  change T.τ u = f.hom K t at hu
  rw [← hu,← map_mul,← map_mul,mul_comm]

theorem source [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive) :
    Semisimple G ∧ SimplyConnected G := by
  constructor
  · apply semisimple_of_perfect red
    apply top_unique
    rw [← Derived.center_generate red]
    refine sup_le le_rfl ?_
    intro x hx
    obtain ⟨t,rfl⟩ := h.central x fun _ => Subgroup.mem_center_iff.mp hx _
    exact h.word K t
  apply CoverAscent.simply_of_torus red h.maximal
  have he : h.torus.splitMap = f := SplitMap.ext fun t =>
    DFunLike.congr_fun h.torus.splitMap_ground t
  rw [he]
  exact h.word _ _

end DiagonalTest

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
