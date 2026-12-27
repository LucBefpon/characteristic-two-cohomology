import CharTwo.VertexOrbitOpenFiniteChart
import CharTwo.VertexOrbitOpenRow
import CharTwo.DegreeChain

/-!
# The finite locally free radicial morphism between quotient schemes

We give a finite cover by principal opens, certify that the indicated
localization is the affine inverse image on arbitrary tests, and give
the actual ring map and basis on each chart.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable {D : Type} [CommRing D] [Algebra K D]

def InverseImage (K : Type) [Field K] {B D : Type} [CommRing B] [Algebra K B]
    [CommRing D] [Algebra K D] {U : Set B} {V : Set D}
    (m : Morphism (represented K V) (represented K U)) (s : B)
    (S : Type) [CommRing S] [Algebra K S] :=
  {p : Test K V S // IsUnit ((m.app p).val s)}

def ChartPullback {U : Set B} {V : Set D} (m : Morphism (represented K V) (represented K U))
    (σ : B →ₐ[K] D) {s : B} (hs : s ∈ U) : Prop :=
  ∃ e : ∀ (S : Type) [CommRing S] [Algebra K S],
      (Localization.Away (σ s) →ₐ[K] S) ≃ InverseImage K m s S,
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Localization.Away (σ s) →ₐ[K] S) (v : S →ₐ[K] T),
      (e T (v.comp p)).val = push v (e S p).val) ∧
    ∀ {S : Type} [CommRing S] [Algebra K S] (p : Localization.Away (σ s) →ₐ[K] S),
      m.app (e S p).val = (principal K hs S (p.comp (awayAlg σ s))).val

structure FiniteCover {U : Set B} {V : Set D} (m : Morphism (represented K V) (represented K U))
    (σ : B →ₐ[K] D) (n : ℕ) : Prop where
  pull : ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K V S), (m.app p).val = p.val.comp σ
  opens : ∀ {S : Type} [CommRing S] [Algebra K S] (p : D →ₐ[K] S),
    Covers (p.comp σ) U ↔ Covers p V
  cover : ∃ L : Finset B, (L : Set B) ⊆ U ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (p : B →ₐ[K] S),
      Covers p U ↔ Covers p L) ∧
    ∀ s ∈ L, FiniteChart σ s n ∧ ∃ hs : s ∈ U, ChartPullback m σ hs

theorem subcover {i : B →ₐ[K] A} [IsDomain A] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (hi : Function.Injective i) (h : Covers i (charts i)) {L : Set B} (hl : L ⊆ charts i)
    (hc : Covers i L) (p : B →ₐ[K] S) : Covers p (charts i) ↔ Covers p L := by
  constructor
  · intro hp
    obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h hp
    apply hu.detect
    rw [hv.square]
    exact hc.comp v
  intro hp
  exact top_unique ((show ⊤ ≤ Ideal.span (p '' L) from le_of_eq hp.symm).trans
    (Ideal.span_mono (Set.image_mono hl)))

end
end CharTwo.OrbitOpen

namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open OrbitOpen
variable {K A B C S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    [Algebra.FiniteType K B]

theorem quotient_chart {s : B} (hs : s ∈ charts (Y.orbitAt y)) :
    ChartPullback (h.quotientMap red) h.upper hs := by
  let := red.domain
  let := h.right_finiteType red.smooth
  have he : (Y.reducedRight y).val.comp h.upper = Y.orbitAt y := rfl
  refine ⟨fun S _ _ => overChart he (h.upper_squares red.smooth) h.locus_embedding
    (h.lower_charts red) Subtype.val_injective (Y.upper_charts y red) hs S,?_,?_⟩
  · intro S T _ _ _ _ p v
    rfl
  intro S _ _ p
  exact chart_square he (h.upper_squares red.smooth) h.locus_embedding
    (h.lower_charts red) Subtype.val_injective (Y.upper_charts y red) hs p

theorem quotient_finite {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    FiniteCover (h.quotientMap red) h.upper (2^e) := by
  let := h.domain
  let := red.domain
  let := h.bounds.domain
  let := h.right_finiteType red.smooth
  obtain ⟨L,hl,hc⟩ := (compatible_cover y h.locus_embedding h.upper_injective
    (h.upper_equivariant red.smooth)).finite
  have hs : (L : Set B) ⊆ charts (Y.orbitAt y) := fun _ hz => (hl hz).1
  refine ⟨fun p => h.quotient_app red p,fun p => h.quotient_preimage red p,L,hs,
    fun p => subcover h.locus_embedding (h.lower_charts red) hs hc p,fun s hz => ?_⟩
  exact ⟨finite_chart h.upper_injective (h.upper_squares red.smooth)
      (pow_pos (by decide) e) (h.upper_degree red.smooth hr) (hl hz).2,
    (hl hz).1,h.quotient_chart red (hl hz).1⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
