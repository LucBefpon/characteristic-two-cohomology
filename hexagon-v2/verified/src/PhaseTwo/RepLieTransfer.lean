import PhaseTwo.RepLieAmbient

/-!
# The Lie chart on an arbitrary reduced presentation of the product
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


variable {z : (R →ₐ[K] K) → LieSpace y W} {dz : ι → LieSpace y W}

theorem lieAmbient_dAt (h : DAt v z dz) (h₀ : z x = 0) :
    DAt v (fun t => lieAmbient s m (z t)) (fun i => lieLinear s (dz i)) := by
  have hu := h.lin (LinearMap.fst K _ _)
  have hw := (h.lin (LinearMap.snd K _ _)).lin (LinearMap.fst K _ _)
  have hv := (h.lin (LinearMap.snd K _ _)).lin (LinearMap.snd K _ _)
  have hl := s.deriv hw (by rw [h₀,map_zero,map_zero])
  have hp := hl.add (hv.lin (adSection hy))
  refine m.deriv hu hp (by rw [h₀]; rfl) ?_
  rw [h₀]
  change s.lift 0 + adSection hy 0 = y
  rw [map_zero,s.lift_zero,add_zero]

theorem lieTest_reg (h : DAt v z dz) (h₀ : z x = 0) (a : W × orbitImage y) :
    Reg (fun t => lieTest s m (z t) a) := by
  obtain ⟨a,b⟩ := a
  have hu := h.lin (LinearMap.fst K _ _)
  have hw := (h.lin (LinearMap.snd K _ _)).lin (LinearMap.fst K _ _)
  have hv := (h.lin (LinearMap.snd K _ _)).lin (LinearMap.snd K _ _)
  have hl := s.deriv hw (by rw [h₀,map_zero,map_zero])
  have h₁ := s.reg hw.reg a
  have h₂ := (hv.lin (adSection hy)).reg.lin ((squarePair G).flip (adSection hy b))
  have h₃ := hl.reg.lin (G.model.ad (adSection hy b))
  have hc := m.reg hu.reg
  have hr := hc.smul (hc.smul (h₁.add (h₂.add h₃)))
  change Reg (fun t => (m.scale (z t).1)^2 • (s.equation (z t).2.1 a +
    (squarePair G (adSection hy (z t).2.2) (adSection hy b) +
      G.model.ad (s.lift (z t).2.1) (adSection hy b))))
  simp_rw [pow_two,mul_smul,G.model.ad_symm (s.lift _)]
  exact hr

variable [IsAlgClosed K] [Module.Finite K W]
    [Algebra.FiniteType K B] [IsReduced B]
    {u : B →ₐ[K] K} {I : Type} [Fintype I]
    (b : Basis I K (LieSpace y W)) {q : MvPolynomial I K →ₐ[K] B}

theorem lie_transfer (hq : Function.Surjective q) (h₀ : coordVec b (u.comp q) = 0)
    (ha : ∀ t, (s.sq (coordVec b t).2.1 = 0 ∧ (coordVec b t).2.2 = 0) ↔
      ∃ c : B →ₐ[K] K, c.comp q = t) :
    ∃ ψ : G.Cone →ₐ[K] B, (∀ c : B →ₐ[K] K,
      (c.comp ψ).comp G.polyD.restrict =
        atVec G.lieBasis (lieAmbient s m (coordVec b (c.comp q)))) ∧ JetAt ψ u := by
  let := G.finite_lie
  have h := coordVec_dAt b (id : tangentSpace (u.comp q) → tangentSpace (u.comp q))
  have hd := (lieLinear_bijective s).comp (coordDir_bijective b (u.comp q))
  refine (lieAmbient_dAt s m h h₀).etale_cone
    Function.bijective_id hd (polynomial_infSmooth K _) hq
    (fun t => (s.sq (coordVec b t).2.1,(coordVec b t).2.2))
    (fun t => lieTest s m (coordVec b t)) (lieTest_reg s m h h₀)
    (by rw [h₀]; exact lieTest_zero s m)
    ?_ (fun t => lieTest_eq s m _)
  intro t
  rw [← ha]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩


end PhaseTwo.Rep
