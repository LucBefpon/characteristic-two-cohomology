import PhaseTwo.ManuscriptEmbeddingUniform
import PhaseTwo.ManuscriptEmbeddingOrbits

/-!
# Global F-regularity in Theorem 8.6

Use a single rational retraction on all affine trivializations of an
effective Cartier divisor. The local equations need no compatibility
hypothesis for the argument. The last identity makes restriction to
smaller principal opens explicit.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

def Global (X : G.AlgebraAction R) : Prop :=
  ∃ (_ : IsDomain R) (_ : CharP R 2), ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E]
    [IsFractionRing R E], ∀ (ι : Type) [Fintype ι] (T : ι → Subalgebra K E)
    [∀ i, IsFractionRing (T i) E] [∀ i, Algebra.FiniteType K (T i)]
    [∀ i, IsIntegrallyClosed (T i)], (∀ i, Boundary X (T i)) →
    ∀ (r : ι → E), (∀ i, r i ∈ T i) → (∀ i, r i ≠ 0) →
    ∃ e : ℕ, 0 < e ∧ ∃ Φ : E →+ E, FLinear e Φ ∧ Φ 1 = 1 ∧
      (∀ i, ∀ z ∈ T i, Φ (z / r i) ∈ T i) ∧
      (∀ x s : E, Φ (x / s^(2^e)) = Φ x / s)

variable [CharP K 2] [IsAlgClosed K]

theorem OnCharts.global (h : OnCharts d X C) (hs : Strong R) : Global X := by
  obtain ⟨_,_,h⟩ := h.all
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro E _ _ _ _ _ ι _ T _ _ _ hB r _ hr
  obtain ⟨D,hd,hc,_⟩ := h E
  obtain ⟨c,hn,k⟩ := common_multiple (R := R) r hr
  choose b hb using k
  obtain ⟨u,V,hv,hvc⟩ := hs c hn
  obtain ⟨U,hu,hu'⟩ := hv.extend (fractions (R := R) (E := E))
  choose n hh using fun i => hd.uniform (T := T i) (hB i) hu hu' (b i)
  let e := Finset.univ.sup n + 1
  let Φ := (iter D e).comp (U.comp (AddMonoidHom.mulRight (algebraMap R E c)))
  have hf : FLinear (e+u) Φ := (iter_linear hc.linear e).comp (hu.scale _)
  refine ⟨e+u,Nat.add_pos_left (Nat.succ_pos _) u,Φ,hf,?_,?_,?_⟩
  · change iter D e (U (1 * algebraMap R E c)) = 1
    rw [one_mul,hu',hvc,map_one,iter_one hc.one]
  · intro i z hz
    change iter D e (U (z / r i * algebraMap R E c)) ∈ T i
    rw [div_mul_eq_mul_div,mul_comm z,←div_mul_eq_mul_div,hb]
    exact hh i e (Nat.le_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))) z hz
  · intro x s
    rw [div_eq_mul_inv,←inv_pow,mul_comm,hf,mul_comm,div_eq_mul_inv]

open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit

theorem theorem8_6_global [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data) (x : Null G) :
    Global (firstUntwist (lieAct red x) red.smooth) ∧
    Global (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨_,_,h⟩ := theorem8_6_splitting red d
  obtain ⟨⟨_,_,l⟩,⟨_,_,g⟩⟩ := h x
  obtain ⟨_,⟨_,hl,hg⟩,_⟩ := paired_face.{0} red d x
  exact ⟨l.global (Strong.of_equiv (Untwist.of K _).symm hl.ring.strong.strong),
    g.global (Strong.of_equiv (Untwist.of K _).symm hg.ring.strong.strong)⟩

end
end PhaseTwo.ManuscriptEmbedding
