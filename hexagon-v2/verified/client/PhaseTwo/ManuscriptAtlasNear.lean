import PhaseTwo.ManuscriptAtlasGerm

/-!
# Principal neighborhoods of the identity and regular families of germs
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

def Near (p : G.Point K → Prop) : Prop :=
  ∃ a : A, G.ε a ≠ 0 ∧ ∀ g : G.Point K, g.eval a ≠ 0 → p g

variable {p q : G.Point K → Prop}

theorem Near.and (hp : Near p) (hq : Near q) : Near (fun g => p g ∧ q g) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hf⟩ := hq
  refine ⟨a*b,by rw [map_mul]; exact mul_ne_zero ha hb,fun g hg => ?_⟩
  rw [map_mul] at hg
  exact ⟨he g (left_ne_zero_of_mul hg),hf g (right_ne_zero_of_mul hg)⟩

theorem Near.mono (hp : Near p) (h : ∀ g, p g → q g) : Near q := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨a,ha,fun g hg => h g (he g hg)⟩

theorem Near.inv (hp : Near p) : Near (fun g => p g⁻¹) := by
  obtain ⟨a,ha,he⟩ := hp
  refine ⟨G.σ a,?_,fun g hg => he g⁻¹ hg⟩
  show (1 : G.Point K)⁻¹.eval a ≠ 0
  rw [inv_one]
  exact ha

theorem Near.finset {ι : Type} (S : Finset ι) {r : G.Point K → ι → Prop}
    (h : ∀ i ∈ S, Near (fun g => r g i)) : Near (fun g => ∀ i ∈ S, r g i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert a s _ ih =>
    have hd := h a (Finset.mem_insert_self ..)
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (hd.and hs).mono fun g h' => by simpa only [Finset.forall_mem_insert] using h'

local notation "ev" => AffineGroup.specialize

theorem avoid {a : T ⊗[K] A} (h : ev T (1 : G.Point K) a ∉ P) :
    Near (fun g : G.Point K => ev T g a ∉ P) := by
  let M := P.restrictScalars K
  have hn : M.mkQ (ev T (1 : G.Point K) a) ≠ 0 :=
    fun h₀ => h ((Submodule.Quotient.mk_eq_zero M).mp h₀)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hn
  let u := l.comp M.mkQ
  let r : A := CharTwo.slice u a
  have eq (g : G.Point K) : g.eval r = u (ev T g a) := by
    rw [specialize_apply]
    exact (slice_exchange u g.eval.toLinearMap a).symm
  refine ⟨r,?_,fun g hg he => hg ((eq g).trans ?_)⟩
  · change (1 : G.Point K).eval r ≠ 0
    rw [eq];exact ne_zero_of_eq_one hl
  exact (congrArg l ((Submodule.Quotient.mk_eq_zero M).mpr he)).trans (map_zero l)

/-- A quotient representation near the identity at P. -/
def Family (P : Ideal T) (f : G.Point K → E) : Prop :=
  ∃ a b : T ⊗[K] A, ev T (1 : G.Point K) b ∉ P ∧
    ∀ g : G.Point K, f g * (ev T g b : E) = ev T g a

end
end PhaseTwo.ManuscriptEmbedding.Atlas
