import PhaseTwo.ManuscriptLateCentralLift
import PhaseTwo.ResidualFinite
import PhaseTwo.RepDMaps
import PhaseTwo.ACPull

/-! # Corollary on translations, squares of the missing coordinates

Split the differential linearly on its image. For a torus character,
the square of the missing coordinate is the same character evaluated on
the restricted square of the linear lift. Together with the downstairs
coordinates these characters span the full dual.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.PhaseTwo.AC MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem section_exists (π : L.Hom G) :
    ∃ s : G.lie →ₗ[K] L.lie, ∀ x, π.tangent (s (π.tangent x)) = π.tangent x := by
  let P := LinearMap.range π.tangent
  obtain ⟨r,hr⟩ := P.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  obtain ⟨s,hs⟩ := π.tangent.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr π.tangent.surjective_rangeRestrict)
  refine ⟨s.comp r,fun x => ?_⟩
  have h : r (π.tangent x) = π.tangent.rangeRestrict x :=
    LinearMap.congr_fun hr (π.tangent.rangeRestrict x)
  rw [LinearMap.comp_apply,h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (π.tangent.rangeRestrict x))

private def forms (π : L.Hom G) : Submodule K (Module.Dual K L.lie) where
  carrier := {f | ∃ p : G.Q, ∀ x : L.lie, L.rsq x = 0 →
    G.model.atVector (π.tangent x) p = (f x)^2}
  zero_mem' := ⟨0,fun x _ => by rw [map_zero,LinearMap.zero_apply,zero_pow (by decide : 2 ≠ 0)]⟩
  add_mem' := by
    rintro f g ⟨p,h⟩ ⟨q,k⟩
    exact ⟨p+q,fun x hx => by rw [map_add,h x hx,k x hx,LinearMap.add_apply,CharTwo.add_sq]⟩
  smul_mem' := by
    rintro c f ⟨p,h⟩
    exact ⟨C (c^2)*p,fun x hx => by
      rw [map_mul,Restricted.atVector_C,h x hx,LinearMap.smul_apply,smul_eq_mul,mul_pow]⟩

variable [IsAlgClosed K]

private theorem toral (red : L.Reductive) (hπ : CentralIsogeny π) (F : L.Flag) (a : F.P) :
    F.T.dChar a ∈ forms π := by
  obtain ⟨s,hs⟩ := section_exists π
  let f := F.T.dChar a
  let p := L.polyD.d (L.model.linear f) + (L.model.linear f)^2
  refine ⟨G.model.law.pull L.model.law s p,fun x hx => ?_⟩
  let y := s (π.tangent x)
  let z := y - x
  have hz : π.tangent z = 0 := by rw [show z = _ from rfl,map_sub,hs,sub_self]
  have he : L.rsq y = L.rsq z := by
    have h := hπ.tangent_ker_rsq_add hz x
    rwa [show x + z = y by unfold z; abel,hx,zero_add] at h
  have ht := F.T.dChar_sq (hπ.tangent_ker_in_torus red F.T F.maximal hz) a
  refine (G.model.law.pull_eval L.model.law s (π.tangent x) p).trans ?_
  change L.model.atVector y p = (f x)^2
  rw [show p = _ from rfl,map_add,L.polynomial_d,he,show f (L.rsq z) = _ from ht,
    map_pow,Restricted.atVector_linear,← CharTwo.add_sq]
  change (f z + f y)^2 = _
  unfold z
  rw [map_sub,CharTwo.sub_eq_add,add_comm (f y),add_assoc,CharTwo.add_self_eq_zero,add_zero]

private theorem all_forms (red : L.Reductive) (hπ : CentralIsogeny π) : forms π = ⊤ := by
  let := L.finite_lie
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K L.lie).surjective v
  have h (f : Module.Dual K L.lie) (hf : f ∈ forms π) : f x = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hv f hf
  have hk : π.tangent x = 0 := by
    apply Subtype.ext
    apply Dual.ext
    intro b
    apply h ((G.jetCovector b).comp π.tangent)
    exact ⟨(G.model.linear (G.jetCovector b))^2,fun y _ => by
      rw [map_pow,Restricted.atVector_linear,LinearMap.comp_apply]⟩
  obtain ⟨F⟩ := flag_existence K L red
  have hx := F.T.dChar_detect (hπ.tangent_ker_in_torus red F.T F.maximal hk)
    (fun a => h _ (toral red hπ F a))
  rw [hx,map_zero]

omit [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem tangent_rsq_zero (π : L.Hom G) {x : L.lie} (hx : L.rsq x = 0) :
    G.rsq (π.tangent x) = 0 :=
  (π.tangent_sq x).symm.trans (by change π.tangent (L.rsq x) = 0; rw [hx,map_zero])

omit [IsAlgClosed K] in
theorem point_eval (π : L.Hom G) (x : L.lie) (hx : L.rsq x = 0) (b : G.Cone) :
    coneEval x hx (π.pullN b) = coneEval (π.tangent x) (tangent_rsq_zero π hx) b := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  rw [Hom.pullN_restrict,coneEval_poly,coneEval_poly]
  exact L.model.law.pull_eval G.model.law π.tangent x p

theorem squares (red : L.Reductive) (hπ : CentralIsogeny π) :
    Local.Squares π.pullN.toRingHom := by
  have hl (f : Module.Dual K L.lie) :
      ∃ b : G.Cone, π.pullN b = (L.polyD.restrict (L.model.linear f))^2 := by
    obtain ⟨p,hp⟩ : f ∈ forms π := by rw [all_forms red hπ]; exact Submodule.mem_top
    refine ⟨G.polyD.restrict p,cone_ext fun x => ?_⟩
    rw [point_eval,coneEval_poly,hp x.val x.property,map_pow,coneEval_poly,
      Restricted.atVector_linear]
  intro a
  obtain ⟨p,rfl⟩ := L.polyD.restrict_surjective a
  change ∃ b, π.pullN b = (L.polyD.restrict p)^2
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap K G.Cone (c^2),?_⟩
    rw [C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,map_pow]
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hq
    exact ⟨b+c,by rw [map_add,hb,hc,map_add,AffineGroup.add_sq K]⟩
  | mul_X p i hp =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hl (L.model.basis.coord i)
    rw [Restricted.linear_coord] at hc
    exact ⟨b*c,by rw [map_mul,hb,hc,map_mul,mul_pow]⟩

theorem lift (redL : L.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
    (y : G.lie) (hy : G.rsq y = 0) : ∃ x : L.lie, L.rsq x = 0 ∧ π.tangent x = y := by
  obtain ⟨u,hu,he⟩ := LocusDescent.lift redL hπ (expPoint redG ⟨y,hy⟩).property
  let x := psiPoint redL ⟨u,hu⟩
  refine ⟨x.val,x.property,?_⟩
  have h := expPoint_commutes_centralIsogeny redL redG hπ x
  rw [show expPoint redL x = ⟨u,hu⟩ from expPoint_psiPoint _ _,he] at h
  exact congrArg Subtype.val ((expEquiv redG).injective (Subtype.ext h))

theorem injective (redL : L.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π) :
    Function.Injective π.pullN := by
  intro a b h
  apply cone_ext
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,rfl⟩ := lift redL redG hπ y hy
  exact (point_eval π x hx a).symm.trans
    ((congrArg (coneEval x hx) h).trans (point_eval π x hx b))

theorem finite (redL : L.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π) :
    π.pullN.toRingHom.Finite := by
  let := (Rep.paired_domains redL).1
  let : Algebra.FiniteType K L.Cone := Algebra.FiniteType.of_surjective _ L.polyD.restrict_surjective
  exact Residual.square_finite (injective redL redG hπ) (squares redL hπ)

end
end PhaseTwo.ManuscriptLate.ConeDescent
