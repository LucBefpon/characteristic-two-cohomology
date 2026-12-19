import CharTwo.SymbolPGLFlags
import CharTwo.SymbolPGLWeights

/-!
# Pullback of the positive root along SL₂ → PGL₂

A nonzero upper root vector on SL₂ is killed by the restricted square.
Its tangent image is nonzero, even though the central quotient has a
nonzero tangent kernel. This detects the actual character on the target.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
attribute [local instance] finite_type
variable {K : Type} [Field K] [CharP K 2]

theorem tangent_nonzero {z : (S K).lie} (hz : z ≠ 0) (hs : (S K).rsq z = 0) :
    (projection K).tangent z ≠ 0 := by
  intro he
  have h (b : A K) (hb : (S K).ε b = 0) (a : B K) (ha : incl K a = SL2.a K * b) :
      z.val.lin b = 0 := by
    have e := congrArg (fun w : (group K).lie => w.val.lin a) he
    change ((projection K).tangent z).val.lin a = 0 at e
    rw [Hom.tangent_apply,projection_pull,ha,(mem_lie _).mp z.property,SL2.ε_a,hb,
      one_mul,zero_mul,add_zero] at e
    exact e
  have hb : SL2.lie K z 1 = 0 := h _ (((S K).mem_m _).mp (SL2.b_mem K)) (ab K) rfl
  have hc : SL2.lie K z 2 = 0 := h _ (((S K).mem_m _).mp (SL2.c_mem K)) (ac K) rfl
  have ha := congrFun (SL2.lie_square K z) 0
  rw [hs,map_zero] at ha
  change 0 = (SL2.lie K z 0)^2 + SL2.lie K z 1 * SL2.lie K z 2 at ha
  rw [hb,zero_mul,add_zero] at ha
  apply hz
  apply (SL2.lie K).injective
  rw [map_zero]
  funext i
  fin_cases i
  · exact sq_eq_zero_iff.mp ha.symm
  · exact hb
  · exact hc

variable [IsAlgClosed K]

theorem tangent_ad (g : (S K).Point K) (z : (S K).lie) :
    localAd ((projection K).point g) ((projection K).tangent z) =
      (projection K).tangent (localAd g z) := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd,localAd,Hom.tangent_apply,Hom.tangent_apply,Hom.tangent_apply,Hom.tangent_apply]
  apply congrArg z.val.lin
  apply (S K).separating_of_smooth (SL2.reductive K).smooth
  intro y
  rw [←Hom.point_eval,←Hom.point_eval,←Hom.point_eval,←Hom.point_eval,conjugate_at,
    conjugate_at,map_mul,map_mul,map_inv,map_inv]

namespace Matched
variable {F : (S K).Flag} {J : (group K).Flag} (h : Matched K F J)

include h in
omit [IsAlgClosed K] in
theorem image_parameter (t : TorusPoints K F.rank) :
    ∃ u, J.T.τ u = (projection K).point (F.T.τ t) := by
  apply MonoidHom.mem_range.mp
  rw [h.torus]
  exact ⟨_,⟨t,rfl⟩,rfl⟩

include h in
theorem positive {a : F.P} (ha : a ≠ 0) {z : (S K).lie} (hz : z ≠ 0)
    (hv : z ∈ subgroupLie F.plus) (hs : (S K).rsq z = 0) (hw : F.T.Weight a z) :
    ∃ c, J.PositiveRoot c ∧ ∀ t u, J.T.τ u = (projection K).point (F.T.τ t) →
      character c u = character a t := by
  let w := (projection K).tangent z
  have hn : w ≠ 0 := tangent_nonzero hz hs
  have hm : w ∈ subgroupLie J.plus := by
    intro p hp
    apply hv
    intro g hg
    change g.eval ((projection K).pull p) = 0
    rw [←Hom.point_eval]
    apply hp
    rw [h.plus]
    exact ⟨g,hg,rfl⟩
  have e (t : TorusPoints K F.rank) :
      localAd ((projection K).point (F.T.τ t)) w = (character a t : K) • w := by
    rw [show w = (projection K).tangent z from rfl,tangent_ad,hw,map_smul]
  have hl : J.T.τ.range ≤ Projective.line (group K).localAction w := by
    rw [h.torus]
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,e t⟩
  obtain ⟨c,hc⟩ := J.T.line_eigen J.T.ad_split hn hl
  have he (t u) (hu : J.T.τ u = (projection K).point (F.T.τ t)) :
      character c u = character a t := by
    apply Units.ext
    apply smul_left_injective K hn
    have hx := hc u
    rw [hu] at hx
    exact hx.symm.trans (e t)
  refine ⟨c,⟨?_,w,hm,hn,hc⟩,he⟩
  intro h0
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) ha
  obtain ⟨u,hu⟩ := h.image_parameter t
  exact ht ((he t u hu).symm.trans (by rw [h0,character_zero,character_zero]))

include h in
theorem root (b : F.Data) (d : J.Data) (t u) (hu : J.T.τ u = (projection K).point (F.T.τ t)) :
    character (α d) u = character (SL2.ω b + SL2.ω b) t := by
  let := (SL2.reductive K).domain
  let a := SL2.ω b + SL2.ω b
  have ha : a ∈ b.roots := by rw [SL2.roots];exact Finset.mem_singleton_self _
  obtain ⟨r,s⟩ := root_structure K (S K) (SL2.reductive K) F b
  let p := (r.rootGroups s).root a ha
  have hn : p.plus.vector ≠ 0 := (r.spaces s).plus_nonzero ha
  obtain ⟨c,hc,he⟩ := h.positive ((b.positive a).mp ha).1 hn
    (p.plus.vector_in (fun x => (p.positive x).1)) p.plus.vector_square p.plus.vector_weight
  rw [← (positive_root d c).mp hc]
  exact he t u hu

end Matched
end
end CharTwo.PGL2
