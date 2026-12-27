import CharTwo.VertexAssociatedNatural
import CharTwo.VertexGorenstein

/-!
# Polynomial bases lifted in height alone

For an increasing multiplicative filtration, lift the parameters and
module generators from a homogeneous polynomial basis of its associated
graded algebra. Products of the lifts have the required symbols. They
therefore give a basis on the filtered algebra without a second grading.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Free Regular
set_option autoImplicit false

variable {σ B K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {H : ℤ → C → Prop} {J : Increasing K R}

/-- The only grading here is the height grading on C. -/
structure Height (K : Type) [Field K] [Algebra K C] [Algebra K R]
    (J : Increasing K R) (H : ℤ → C → Prop) where
  equiv : C ≃ₐ[K] J.Gr
  bottom : J.space (-1) = ⊥
  grade (q : ℤ) (z : C) : H q z ↔ equiv z ∈ J.grade q

namespace Height

variable (E : Height K J H)

def A : Associated K J (concentrated C) (concentrated R) :=
  Associated.forget E.equiv E.bottom

theorem representative {q : ℤ} {z : C} (hz : H q z) : ∃ x, E.A.Rep q z x := by
  obtain ⟨x,hx⟩ := (E.grade q z).mp hz
  exact ⟨x.val,x.property,hx⟩

theorem projection (G : Grading (algebraMap K C) H) (i : ℕ) (z : C) :
    E.A.proj i z = G.proj i z := by
  obtain ⟨S,hS⟩ := G.decompose z
  rw [← hS,map_sum,map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [G.on_pure (G.homogeneous q z)]
  obtain ⟨x,hx⟩ := (E.grade q _).mp (G.homogeneous q z)
  apply E.A.equiv.injective
  rw [E.A.equiv_proj]
  change J.component _ (E.equiv _) = E.equiv _
  rw [← hx]
  split
  · next h => subst q;rw [J.component_term,hx]
  next h => rw [J.component_other h,map_zero]

variable {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}

/-- Arbitrary choices of lifts, with the specified symbols. -/
structure Lifts (E : Height K J H) (d : ℕ) (w : B → ℕ) (r : σ → C) (g : B → C)
    (s : σ → R) (u : B → R) : Prop where
  parameter (i : σ) : E.A.Rep d (r i) (s i)
  generator (b : B) : E.A.Rep (w b) (g b) (u b)

theorem lifts [Fintype σ] (P : Presentation K H d w r g) :
    ∃ (s : σ → R) (u : B → R), E.Lifts d w r g s u := by
  choose s hs using fun i => E.representative (P.parameter i)
  choose u hu using fun b => E.representative (P.generator b)
  exact ⟨s,u,hs,hu⟩

namespace Lifts
variable {E} (U : E.Lifts d w r g s u)

include U in
theorem term (k : Key σ B) : E.A.Rep (weight d w k) (word r g k) (word s u k) := by
  obtain ⟨b,a⟩ := k
  induction a using Finsupp.induction with
  | zero =>
    rw [word_zero,word_zero,weight,map_zero,mul_zero,zero_add]
    exact U.generator b
  | single_add i n a _ _ ih =>
    clear * - U a i n b ih
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [add_comm n 1,Finsupp.single_add,add_assoc,word_succ,word_succ]
      have hw : weight d w (b,Finsupp.single i 1 + (Finsupp.single i n + a)) =
          d + weight d w (b,Finsupp.single i n + a) := by
        rw [weight,weight,map_add,Finsupp.degree_single,mul_add,mul_one,add_assoc]
      rw [hw,Nat.cast_add]
      exact (U.parameter i).mul h

variable [Fintype σ] (P : Presentation K H d w r g)

def linearLift (P : Presentation K H d w r g) (s : σ → R) (u : B → R) :=
  P.basis.constr K (word s u)

theorem linearLift_word (s : σ → R) (u : B → R) (k : Key σ B) :
    linearLift P s u (word r g k) = word s u k := by
  rw [← P.basis_eq]
  exact P.basis.constr_basis K _ k

include U in
theorem represent (G : Grading (algebraMap K C) H) (n : ℕ) (z : C) :
    E.A.Rep n (E.A.proj n z) (linearLift P s u (E.A.proj n z)) := by
  have hz : z ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k,rfl⟩ := hz
    rw [E.projection G,G.on_pure (P.term G k)]
    split
    · next h => rw [linearLift_word,h];exact U.term _
    rw [map_zero]
    exact E.A.zero _
  | zero => rw [map_zero,map_zero];exact E.A.zero _
  | add _ _ _ _ hx hy => rw [map_add,map_add];exact hx.add hy
  | smul c z _ hz => rw [map_smul,map_smul];exact hz.smul c

def choice (U : E.Lifts d w r g s u) (P : Presentation K H d w r g)
    (G : Grading (algebraMap K C) H) :
    Associated.Choice E.A (concentratedGrading K C) (concentratedGrading K R) where
  lift := linearLift P s u
  commute q z := by
    change linearLift P s u ((if q = 0 then AddMonoidHom.id C else 0) z) =
      (if q = 0 then AddMonoidHom.id R else 0) _
    split
    · rfl
    exact map_zero _
  represent := U.represent P G

variable (G : Grading (algebraMap K C) H)

theorem equiv_word (k : Key σ B) : (U.choice P G).equiv (word r g k) = word s u k :=
  linearLift_word P s u _

include U P G in
theorem presentation : Presentation K (fun q x => x ∈ J.space q) d w s u := by
  let e := (U.choice P G).equiv
  have he : word s u = e.toLinearMap ∘ word r g := funext fun k => (U.equiv_word P G k).symm
  refine ⟨P.pos,P.bound,fun i => (U.parameter i).choose,fun b => (U.generator b).choose,?_,?_⟩
  · rw [he]
    exact P.independent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  rw [he,Set.range_comp,← Submodule.map_span,P.spanning,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

end Lifts
end Height
end CharTwo.Vertex.Transfer
