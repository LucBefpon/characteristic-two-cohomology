import PhaseTwo.CentralCocycleBorel
import CharTwo.CartanAlgebra

/-!
# Regular families and changes of coefficients
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def RegularFamily (G : AffineGroup K A) (b : G.Point K → V) : Prop :=
  ∀ l : V →ₗ[K] K, ∃ a : A, ∀ g : G.Point K, g.eval a = l (b g)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem RegularFamily.map {b : G.Point K → V} (h : RegularFamily G b)
    (f : V →ₗ[K] W) : RegularFamily G (fun g => f (b g)) :=
  fun l => h (l.comp f)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem RegularFamily.restrict {b : G.Point K → V} (h : RegularFamily G b)
    {S : Submodule K V} (hb : ∀ g, b g ∈ S) :
    RegularFamily G (fun g => (⟨b g,hb g⟩ : S)) := by
  intro l
  obtain ⟨f,hf⟩ := l.exists_extend
  obtain ⟨a,ha⟩ := h f
  exact ⟨a,fun g => (ha g).trans (LinearMap.congr_fun hf ⟨b g,hb g⟩)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem RegularFamily.sub {b c : G.Point K → V} (h : RegularFamily G b)
    (hc : RegularFamily G c) : RegularFamily G (fun g => b g - c g) := by
  intro l
  obtain ⟨a,ha⟩ := h l
  obtain ⟨a',ha'⟩ := hc l
  exact ⟨a-a',fun g => by rw [map_sub,ha,ha',map_sub]⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem regular_difference (G : AffineGroup K A) (a : A) :
    RegularFamily G (fun g => G.regularL g a - a) := by
  refine RegularFamily.sub (fun l => regular_coefficients G l a) (fun l => ?_)
  exact ⟨algebraMap K A (l a),fun g => g.eval.commutes _⟩

end PhaseTwo.CentralCocycle
