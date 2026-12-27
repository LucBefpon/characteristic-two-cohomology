import PhaseTwo.ManuscriptLateConeTranslate
import PhaseTwo.ManuscriptLateConstantRank

/-! # Corollary on translations, scheme fibers of the restricted nullcone

Given lifts of two ground-field points, moving the origin from one lift
to the other identifies their full fibers by inverse algebra maps.
-/
namespace PhaseTwo.ManuscriptLate.ConeDescent
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.Extension.Rigidity
open PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}
  {x y : G.Cone →ₐ[K] K} {a b : L.Cone →ₐ[K] K}

def Moves (π : L.Hom G) (x y : G.Cone →ₐ[K] K) (a b : L.Cone →ₐ[K] K)
    (u : fiberRing π.pullN y →ₐ[K] fiberRing π.pullN x) : Prop :=
  ∀ f, u (values (fiberQuot π.pullN y) f) = values (fiberQuot π.pullN x) f -
    algebraMap K _ (values a f) + algebraMap K _ (values b f)

theorem Moves.comp {p : fiberRing π.pullN y →ₐ[K] fiberRing π.pullN x}
    {q : fiberRing π.pullN x →ₐ[K] fiberRing π.pullN y}
    (hp : Moves π x y a b p) (hq : Moves π y x b a q) :
    p.comp q = AlgHom.id K (fiberRing π.pullN x) := by
  have h : (p.comp q).comp (fiberQuot π.pullN x) = fiberQuot π.pullN x := by
    apply values_ext
    apply LinearMap.ext
    intro f
    rw [values_map,AlgHom.comp_apply,hq,map_add,map_sub,hp,AlgHom.commutes,AlgHom.commutes]
    abel
  apply AlgHom.ext
  intro r
  obtain ⟨c,rfl⟩ := fiberQuot_surjective π.pullN x r
  exact DFunLike.congr_fun h c

variable [IsAlgClosed K]

theorem move (hs : Semisimple L) (hc : SimplyConnected L) (hπ : CentralIsogeny π)
    (ha : a.comp π.pullN = x) (hb : b.comp π.pullN = y) :
    ∃ p, Moves π x y a b p := by
  let i := Algebra.ofId K (fiberRing π.pullN x)
  let t := fiberQuot π.pullN x
  have he : t.comp π.pullN = (i.comp a).comp π.pullN := by
    rw [AlgHom.comp_assoc,ha]
    exact (fiberCartesian π.pullN x).1.symm
  have hw := difference hs.reductive hπ he
  obtain ⟨s,hs',_⟩ := translate hs hc hπ hw (i.comp b)
  have hy : i.comp y = s.comp π.pullN := by
    rw [← hb,← AlgHom.comp_assoc]
    exact (projection (π := π) (x := s) (y := i.comp b)
      (by rw [hs',add_sub_cancel_right]; exact hw)).symm
  obtain ⟨p,⟨_,hp⟩,_⟩ := (fiberCartesian π.pullN y).lift i s hy
  refine ⟨p,fun f => ?_⟩
  rw [← values_map,hp,hs',LinearMap.add_apply,LinearMap.sub_apply,values_map,values_map]
  rfl

theorem lift_point (redL : L.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
    (y : G.Cone →ₐ[K] K) : ∃ a : L.Cone →ₐ[K] K, a.comp π.pullN = y := by
  obtain ⟨z,hz,he⟩ := lift redL redG hπ _ (lieOfConePoint y).property
  refine ⟨coneEval z hz,AlgHom.ext fun c => ?_⟩
  rw [AlgHom.comp_apply,point_eval]
  have h : coneEval (π.tangent z) (tangent_rsq_zero π hz) = y := by
    let v : {x : G.lie // G.rsq x = 0} := ⟨π.tangent z,tangent_rsq_zero π hz⟩
    exact (congrArg (fun t : {x : G.lie // G.rsq x = 0} => coneEval t.val t.property)
      (show v = lieOfConePoint y from Subtype.ext he)).trans (coneEval_lieOfConePoint y)
  rw [h]

theorem fiber_equiv (hs : Semisimple L) (hc : SimplyConnected L) (redG : G.Reductive)
    (hπ : CentralIsogeny π) (x y : G.Cone →ₐ[K] K) :
    Nonempty (fiberRing π.pullN x ≃ₐ[K] fiberRing π.pullN y) := by
  obtain ⟨a,ha⟩ := lift_point hs.reductive redG hπ x
  obtain ⟨b,hb⟩ := lift_point hs.reductive redG hπ y
  obtain ⟨p,hp⟩ := move hs hc hπ ha hb
  obtain ⟨q,hq⟩ := move hs hc hπ hb ha
  exact ⟨AlgEquiv.ofAlgHom q p (hq.comp hp) (hp.comp hq)⟩

end
end PhaseTwo.ManuscriptLate.ConeDescent
