import PhaseTwo.RepLiePresentation

/-!
# Transverse restricted law and affine factors in the local model
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

variable (s : LieSlice hy W) (m : LieMotion y)

open MvPolynomial
variable {H : AffineGroup K B}


structure LieBase (s : LieSlice hy W) (H : AffineGroup K B) (U : Type)
    [AddCommGroup U] [Module K U] where
  incl : W →ₗ[K] H.lie × U
  inj : Function.Injective incl
  sq : ∀ w, s.sq w = 0 ↔ H.rsq (incl w).1 = 0
  onto : ∀ z : H.lie × U, H.rsq z.1 = 0 → z ∈ incl.range

variable {s} (L : LieBase s H U)

def baseRet : (H.lie × U) →ₗ[K] W :=
  (L.incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.inj)).choose

theorem baseRet_incl (w : W) : baseRet L (L.incl w) = w :=
  LinearMap.congr_fun
    (L.incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.inj)).choose_spec w

theorem baseIncl_ret (z : H.lie × U) (hz : H.rsq z.1 = 0) :
    L.incl (baseRet L z) = z := by
  obtain ⟨w,rfl⟩ := L.onto z hz
  rw [baseRet_incl]

def chartInput : (H.lie × U × orbitImage y) →ₗ[K] LieSpace y W where
  toFun z := (z.2.2,baseRet L (z.1,z.2.1),0)
  map_add' a b := by
    change (_,baseRet L ((a.1,a.2.1)+(b.1,b.2.1)),0) = _
    rw [map_add]
    simp only [Prod.mk_add_mk,add_zero]
    rfl
  map_smul' k a := by
    change (_,baseRet L (k • (a.1,a.2.1)),0) = _
    rw [map_smul]
    simp only [RingHom.id_apply,Prod.smul_mk,smul_zero]
    rfl

def chartReturn : LieSpace y W →ₗ[K] (H.lie × U × orbitImage y) where
  toFun z := ((L.incl z.2.1).1,(L.incl z.2.1).2,z.1)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
  map_smul' k a := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,Prod.smul_mk]

theorem chartReturn_input (z : H.lie × U × orbitImage y) (hz : H.rsq z.1 = 0) :
    chartReturn L (chartInput L z) = z := by
  obtain ⟨a,w,u⟩ := z
  have h := baseIncl_ret L (a,w) hz
  change ((L.incl (baseRet L (a,w))).1,(L.incl (baseRet L (a,w))).2,u) = (a,w,u)
  rw [h]

theorem chartInput_range (a : LieSpace y W) :
    (s.sq a.2.1 = 0 ∧ a.2.2 = 0) ↔
      ∃ z : H.lie × U × orbitImage y, H.rsq z.1 = 0 ∧ chartInput L z = a := by
  constructor
  · obtain ⟨u,w,v⟩ := a
    rintro ⟨hw,hv⟩
    refine ⟨((L.incl w).1,(L.incl w).2,u),(L.sq w).mp hw,?_⟩
    exact Prod.ext rfl (Prod.ext (baseRet_incl L w) hv.symm)
  rintro ⟨⟨a,e,t⟩,ha,rfl⟩
  change s.sq (baseRet L (a,e)) = 0 ∧ (0 : orbitImage y) = 0
  rw [L.sq,baseIncl_ret L (a,e) ha]
  exact ⟨ha,rfl⟩


variable [Algebra.FiniteType K B] [IsAlgClosed K] [Module.Finite K W] {n : ℕ}
    (b : Basis (Fin n) K (U × orbitImage y))

theorem lie_product_chart :
    ∃ ψ : G.Cone →ₐ[K] coneProd H n, JetAt ψ (coneProdOrigin H) ∧
      (coneProdOrigin H).comp ψ = coneEval y hy ∧
      ∀ z : coneProd H n →ₐ[K] K, (z.comp ψ).comp G.polyD.restrict =
        atVec G.lieBasis (lieAmbient s m (chartInput L (coneProdVec H b z))) := by
  let := G.finite_lie
  let := coneProd_finite (n := n) H
  let := coneProd_reduced (n := n) H
  let c := Module.finBasis K (LieSpace y W)
  obtain ⟨q,hq,hq'⟩ := coneProd_presentation H b c (chartInput L) (chartReturn L)
    (chartReturn_input L)
  have h₀ : coordVec c ((coneProdOrigin H).comp q) = 0 := by
    rw [hq',coneProd_origin,map_zero]
  have he (t) : (s.sq (coordVec c t).2.1 = 0 ∧ (coordVec c t).2.2 = 0) ↔
      ∃ z : coneProd H n →ₐ[K] K, z.comp q = t := by
    rw [chartInput_range L]
    constructor
    · rintro ⟨a,h₁,h₂⟩
      obtain ⟨z,rfl⟩ := coneProd_range H b h₁
      refine ⟨z,?_⟩
      rw [← atVec_coordVec c (z.comp q),hq',h₂,atVec_coordVec]
    rintro ⟨z,rfl⟩
    exact ⟨_,coneProd_sq H b z,(hq' z).symm⟩
  obtain ⟨ψ,hψ,hj⟩ := lie_transfer s m c hq h₀ he
  refine ⟨ψ,hj,?_,fun z => by rw [hψ,hq']⟩
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective a
  change (((coneProdOrigin H).comp ψ).comp G.polyD.restrict) p = atVec G.lieBasis y p
  rw [hψ,h₀]
  change atVec G.lieBasis (m.move 0 (s.lift 0 + adSection hy 0)) p = _
  rw [m.init,s.lift_zero,map_zero,add_zero]

end PhaseTwo.Rep
