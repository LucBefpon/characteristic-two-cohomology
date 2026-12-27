import PhaseTwo.ManuscriptPicardSectionTest
import PhaseTwo.ManuscriptSpringerRank

/-!
# The directions used for the regular orbit

Besides ordinary conjugations, let the simple-root values of a conjugating
torus element vary independently. Add one transverse line per factor.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open PhaseTwo.Manuscript.Forms
open PhaseTwo.Manuscript.Forms.Parameter

variable [Infinite K]

structure Lines (D : System d) where
  root : ∀ i, F.Parameter (D.α i)
  spans : ∀ i (v : G.lie), F.T.Weight (D.α i) v →
    ∃ c : K, v = c • vector (root i)

theorem lines [IsAlgClosed K] [Algebra.FiniteType K A] (g : Geometry d) (hr : d.RootRank)
    (D : System d) : Nonempty (Lines D) := by
  choose q _ hq using fun i => ManuscriptSpringer.line g hr (D.α i)
    (g.positive (mem_simpleRoots.mp (D.simple i)).1)
  exact ⟨⟨q,hq⟩⟩

theorem vector_weight (q : F.Parameter a) : F.T.Weight a (vector q) := by
  have h := Path.tangent_weight q.scaled (by decide : 0 < 1) (Path.first_flat _)
  rw [Int.natCast_one,one_smul] at h
  exact h

def flank (q : Lines D) (z : Fin F.rank → K) (i : Fin F.rank) : G.lie :=
  localAd (D.word (before i) z) (vector (q.root i))

def twist (D : System d) (z : Fin F.rank → K) (i : Fin F.rank) : G.lie :=
  localAd (D.word (before i) z)
    (((-z i) • vector (D.pin i).plus) + localAd (D.factor i (z i)) (axis D i))

def sweep (q : Lines D) (z : Fin F.rank → K) :
    G.lie × (Fin F.rank → K) × (Fin F.rank → K) →ₗ[K] G.lie :=
  let a := LinearMap.fst K G.lie ((Fin F.rank → K) × (Fin F.rank → K))
  let b := LinearMap.snd K G.lie ((Fin F.rank → K) × (Fin F.rank → K))
  let c := LinearMap.fst K (Fin F.rank → K) (Fin F.rank → K)
  let e := LinearMap.snd K (Fin F.rank → K) (Fin F.rank → K)
  a - (localAd (D.cells z)).comp a +
    (Fintype.linearCombination K (twist D z)).comp (c.comp b) +
    (Fintype.linearCombination K (flank q z)).comp (e.comp b)

theorem sweep_apply (q : Lines D) (z : Fin F.rank → K) (x : G.lie)
    (s t : Fin F.rank → K) : sweep q z (x,s,t) = x - localAd (D.cells z) x +
      ∑ i, s i • twist D z i + ∑ i, t i • flank q z i := rfl

variable {q : Lines D}

theorem test_of_dual (h : (sweep q z).dualMap f = 0) : Test D z f where
  fixed := by
    apply LinearMap.ext
    intro v
    have he : f (sweep q z (v,0,0)) = 0 := DFunLike.congr_fun h _
    simp only [sweep_apply,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,map_sub,
      sub_eq_zero] at he
    exact he.symm
  simple := by
    intro u i l he
    rintro ⟨v,hv,hn⟩
    obtain ⟨c,rfl⟩ := q.spans i v hv
    have hm : f (sweep q z (0,0,Pi.single i c)) = 0 := DFunLike.congr_fun h _
    simp [sweep_apply,Pi.single_apply,flank,(parts he).2] at hm
    exact hn (by rw [stage,LinearMap.comp_apply,map_smul,map_smul,smul_eq_mul];exact mul_eq_zero.mpr hm)

theorem full_of_dual (h : (sweep q z).dualMap f = 0) : FullTest D z f where
  toTest := test_of_dual h
  torus := by
    intro u i l he
    have hm : f (sweep q z (0,Pi.single i 1,0)) = 0 := DFunLike.congr_fun h _
    simp [sweep_apply,Pi.single_apply] at hm
    rw [twist,(parts he).2,map_add,map_add,map_smul,map_smul] at hm
    have hz : stage D z f u (vector (D.pin i).plus) = 0 :=
      by_contra fun hn => (test_of_dual h).simple u i l he ⟨_,vector_weight _,hn⟩
    rw [stage,LinearMap.comp_apply] at hz
    rw [next,stage,LinearMap.comp_apply]
    simpa only [hz,smul_zero,zero_add,System.factor,localAd_mul] using hm

theorem full [Algebra.FiniteType K A] (g : Geometry d) (q : Lines D) (z : Fin F.rank → K) :
    Function.Surjective (sweep q z) := by
  rw [← LinearMap.dualMap_injective_iff,injective_iff_map_eq_zero]
  exact fun _ h => zero g (full_of_dual h)

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
