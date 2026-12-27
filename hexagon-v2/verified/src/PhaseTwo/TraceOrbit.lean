import PhaseTwo.TraceProduct
import PhaseTwo.TraceFactor
import PhaseTwo.DefectGoodSquare
import PhaseTwo.Splitting

/-!
# Factorization on the reduced orbit cover

Invert the orbit map so right translation represents the given group
action. The reduced centralizer gives the entire range of the untwisted
algebra. The Borel derivative test then forces factorization of the top
product through the generating Cartier operator.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {X : G.AlgebraAction R} {j : R →ₐ[K] A}

def LeftFixed (n : G.Point K) (a : A) : Prop :=
  ∀ g : G.Point K, g * n * g⁻¹ = n → G.regularL g a = a

structure Chart (p : d.RootGroups) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop where
  inj : Function.Injective j
  act : ∀ (g : G.Point K) x, j (X.act g x) = G.regularR g (j x)
  image : ∀ a : A, a ∈ j.range ↔ LeftFixed p.n a

namespace Chart

variable (e : Chart p X j)
include e

omit [IsAlgClosed K] [CharP K 2] in
theorem fixed (x : R) : LeftFixed p.n (j x) := (e.image _).mp ⟨x,rfl⟩

omit [IsAlgClosed K] [CharP K 2] in
theorem deriv (sep : G.separating) (v : G.lie) (x : R) :
    j (X.rep.action v.val x) = Cartier.field G v (j x) := by
  have hi := (Representation.intertwines_points sep X.rep G.rightRegular.rep j.toLinearMap).mpr
    (fun g y => by rw [G.rightRegular_points,X.act_rep];exact (e.act g y).symm)
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp hi v.val x).symm

theorem preserve (sep : G.separating) (S : Submodule K R)
    (hs : ∀ g, ∀ x ∈ S, X.act g x ∈ S) {x : R} (hx : x ∈ S) :
    ∃ y ∈ S, j y = borel p (j x) := by
  apply borel_stable p sep (S.map j.toLinearMap) _ (Submodule.mem_map_of_mem hx)
  rintro g _ ⟨t,ht,rfl⟩
  exact ⟨X.act g t,hs g t ht,e.act g t⟩

theorem operator (sep : G.separating) :
    ∃ P : R →+ R, ∀ x, j (P x) = borel p (j x) := by
  choose f _ hf using fun x => e.preserve sep ⊤ (fun _ _ _ => trivial)
    (show x ∈ (⊤ : Submodule K R) from trivial)
  exact ⟨{ toFun := f
           map_zero' := e.inj (by rw [hf,map_zero,map_zero])
           map_add' := fun x y => e.inj (by rw [hf,map_add j x,map_add,map_add j,hf,hf]) },hf⟩

variable [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem square (red : G.Reductive) {a : R} {b : A} (hb : b^2 = j a) :
    ∃ u, u^2 = a := by
  let := red.domain
  let := G.coordinate_char
  have hm : b ∈ j.range := by
    apply (e.image b).mpr
    intro g hg
    apply frobenius_inj A 2
    change (Arc.leftPull g b)^2 = b^2
    rw [← map_pow,hb]
    exact e.fixed a g hg
  obtain ⟨u,rfl⟩ := hm
  exact ⟨u,e.inj ((map_pow j u 2).trans hb)⟩

theorem decompose (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap)
    {C : R →+ R} (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    {z : R} (hz : C z = 1) (y : R) :
    borel p (j y) = borel p (j z) * (j (C y))^2 := by
  let := red.domain
  let := Function.Injective.isDomain j e.inj
  have sep := G.separating_of_smooth red.smooth
  obtain ⟨P,hP⟩ := e.operator sep
  have hm (u w : R) : P (u^2*w) = u^2*P w := by
    apply e.inj
    rw [hP,map_mul j,map_mul j,map_pow j,hP,borel_semi]
  have ht (a : R) (ha : ∀ v : G.lie, (∀ y, P (X.rep.action v.val y) = 0) →
      X.rep.action v.val a = 0) : ∃ b, b^2 = a := by
    have kill (v : G.lie) (hv : ∀ x, borel p (Cartier.field G v x) = 0) :
        Cartier.field G v (j a) = 0 := by
      rw [← e.deriv sep,ha v (fun x => e.inj (by rw [hP,e.deriv sep,hv,map_zero])),map_zero]
    obtain ⟨b,hb⟩ := DefectGood.exists_left_square red hs hnod hrank hex hw himp (e.fixed a)
      (fun v hv => kill v (borel_torus p sep hv)) (fun i hi => kill _ (borel_positive hs ⟨i,hi⟩))
    exact e.square red hb
  rw [← hP,← hP,factor X sep h hc P hm ht hz y,map_mul,map_pow]

end Chart

variable [Algebra.FiniteType K A]

theorem tate_chart (red : G.Reductive) (p : d.RootGroups) :
    ∃ j, Chart p (G.tateUntwist red.smooth) j := by
  let r : d.CascadeParameters := ⟨p.member⟩
  obtain ⟨hn,_,o,_⟩ := (d.degrees red).both r (r.negative red)
  let Y := G.involutionAction red.smooth
  let y := involutionEval r.n hn
  let f := red.tateEvaluation.toAlgHom
  let i := Y.orbitRoot y f red.smooth
  refine ⟨G.σ.comp i, G.involutive.injective.comp
    (Y.orbitRoot_injective y f red.smooth o.group.bounds.detect),?_,?_⟩
  · intro g x
    have he := Y.orbitRoot_act y f red.smooth G.tateAction (G.tate_factors red.smooth)
      (G.evalT_rational red.smooth) g x
    exact (congrArg G.σ he).trans (G.regular_inv g (i x))
  intro a
  constructor
  · rintro ⟨x,rfl⟩ g hg
    have hx := Y.orbitRoot_invariant y f red.smooth x g
      ((mem_involution_stabilizer_iff red.smooth hn g).mpr hg)
    change G.regularL g (G.σ (i x)) = G.σ (i x)
    rw [← G.regular_inv']
    exact congrArg G.σ hx
  intro ha
  have hm : G.σ a ∈ i.range := by
    rw [show i.range = _ from o.group.bounds.root_range red.smooth]
    intro g hg
    change G.regularR g (G.σ a) = G.σ a
    rw [← G.regular_inv,ha g ((mem_involution_stabilizer_iff red.smooth hn g).mp hg)]
  obtain ⟨x,hx⟩ := hm
  exact ⟨x,(congrArg G.σ hx).trans (G.involutive a)⟩

theorem invariant_tate (red : G.Reductive) (d : F.Data) :
    ∃ C : Untwist K G.T →+ Untwist K G.T, Generator C ∧
      ∀ (g : G.Point K) x, (G.tateUntwist red.smooth).act g (C x) =
        C ((G.tateUntwist red.smooth).act g x) := by
  obtain ⟨C,hC,hg⟩ := invariant_cup red d
  let e := (G.barExt.trans (splitting red)).toRingEquiv.trans (Untwist.of K G.T)
  obtain ⟨D,hD,h⟩ := change_ring e hC
  refine ⟨D,hD,fun g x => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  have he (y : G.H) : (G.tateUntwist red.smooth).act g (e y) = e (G.cupAction.act g y) := by
    unfold tateUntwist
    rw [AlgebraAction.untwist_act]
    apply congrArg (Untwist.of K G.T)
    change G.tateAction.act g (splitting red (G.barExt y)) =
      splitting red (G.barExt (G.cupAction.act g y))
    exact (Equivariant.on_act (splitting_spec red).equivariant.1 g (G.barExt y)).trans
      (congrArg (splitting red) (Equivariant.on_act G.bar_to_ext g y))
  rw [h,he,he,h,hg]

end
end PhaseTwo.Trace
