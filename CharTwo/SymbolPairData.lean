import CharTwo.SymbolPairIsomorphism
import CharTwo.SymbolIndexTransport

/-!
# Transport of the root data along isomorphisms

Conjugation is intertwined already on the universal point. In particular,
the comparison of the Lie weights does not use faithfulness of the action
of the differentiated torus.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

theorem conjugation_pull (f : G.Hom H) (x : G.Point K) (b : B) :
    f.pull ((conjugate (f.point x)).pull b) = (conjugate x).pull (f.pull b) := by
  change ((conjugate (f.point x)).point (f.point G.generic)).eval b =
    (f.point ((conjugate x).point G.generic)).eval b
  rw [conjugate_point,conjugate_point,map_mul,map_mul,map_inv]
  rfl

theorem conjugation_tangent (f : G.Hom H) (x : G.Point K) (v : G.lie) :
    (conjugate (f.point x)⁻¹).tangent (f.tangent v) =
      f.tangent ((conjugate x⁻¹).tangent v) := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [← map_inv,Hom.tangent_apply,Hom.tangent_apply,Hom.tangent_apply,Hom.tangent_apply,
    conjugation_pull]

theorem inv_tangent (v : G.lie) : i.inv.tangent (i.hom.tangent v) = v := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,Hom.tangent_apply]
  exact congrArg v.val.lin (i.coordinates.apply_symm_apply a)

theorem tangent_ne {v : G.lie} (hv : v ≠ 0) : i.hom.tangent v ≠ 0 := by
  intro he
  exact hv (by rw [← i.inv_tangent v,he,map_zero])

theorem member_tangent (f : G.Hom H) {M : Subgroup (G.Point K)} {N : Subgroup (H.Point K)}
    (h : ∀ g ∈ M, f.point g ∈ N) {v : G.lie} (hv : v ∈ subgroupLie M) :
    f.tangent v ∈ subgroupLie N := by
  intro b hb
  exact hv (f.pull b) (fun g hg => hb _ (h g hg))

variable {F : G.Flag}

theorem move_positive (a : F.P) : (i.moveFlag F).PositiveRoot a ↔ F.PositiveRoot a := by
  constructor
  · rintro ⟨ha,v,hv,hn,hw⟩
    refine ⟨ha,i.inv.tangent v,member_tangent _ (fun g hg =>
      (i.move_plus F _).mp (by rw [i.hom_point];exact hg)) hv,
      i.reverse.tangent_ne hn,fun t => ?_⟩
    have he := conjugation_tangent i.inv ((i.moveFlag F).T.τ t) v
    rw [hw,map_smul,i.move_τ,i.inv_point] at he
    exact he
  · rintro ⟨ha,v,hv,hn,hw⟩
    refine ⟨ha,i.hom.tangent v,member_tangent _ (fun g hg => (i.move_plus F g).mpr hg) hv,
      i.tangent_ne hn,fun t => ?_⟩
    rw [i.move_τ,conjugation_tangent,hw,map_smul]

theorem move_coroot {a : F.P} {y : F.Y} (h : F.Coroot a y) :
    (i.moveFlag F).Coroot a y := by
  obtain ⟨e,n,hn⟩ := h
  refine ⟨e,i.hom.point n,fun t => ?_⟩
  rw [i.move_τ,i.move_τ,← map_inv,← map_mul,← map_mul,hn]

theorem move_longest {w : F.P ≃ₗ[ℤ] F.P} (h : F.Longest w) : (i.moveFlag F).Longest w := by
  obtain ⟨n,hb,hn⟩ := h
  refine ⟨i.hom.point n,fun g => ?_,fun t => ?_⟩
  · obtain ⟨x,rfl⟩ := (show Function.Surjective (i.hom.point (R := K)) from
      (i.points K).surjective) g
    rw [i.move_plus,← map_inv,← map_mul,← map_mul,i.move_minus,hb]
  · obtain ⟨u,hu,he⟩ := hn t
    refine ⟨u,?_,he⟩
    rw [i.move_τ,i.move_τ,← map_inv,← map_mul,← map_mul,hu]

def moveData (d : F.Data) : (i.moveFlag F).Data where
  roots := d.roots
  positive a := (d.positive a).trans (i.move_positive a).symm
  coroot := d.coroot
  reflection a ha := i.move_coroot (d.reflection a ha)
  w₀ := d.w₀
  longest := i.move_longest d.longest
  cascade := d.cascade
  recursion := d.recursion

end
end CharTwo.AffineGroup.Isomorphism
