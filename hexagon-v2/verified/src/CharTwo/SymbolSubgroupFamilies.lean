import CharTwo.SymbolConeFamily
import CharTwo.SymbolLieKolchin

/-!
# Regular vector families and invariant hyperplanes on subgroups
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {B : Subgroup (G.Point K)} {π : Action K B V}

def contragredient (π : Action K B V) : Action K B (Module.Dual K V) where
  toFun b := (π b⁻¹).dualMap
  map_one' := by
    rw [inv_one,map_one]
    rfl
  map_mul' b c := by
    rw [mul_inv_rev,map_mul]
    rfl

variable [Module.Finite K V]

theorem RegularOn.contragredient (h : RegularOn π) : RegularOn (contragredient π) := by
  intro e f
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K V).surjective f
  obtain ⟨a,ha⟩ := h x e
  refine ⟨G.σ a,fun b => ?_⟩
  rw [← Point.inv_eval]
  exact ha b⁻¹

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem SolvableConnected.hyperplane [Nontrivial V] (h : G.SolvableConnected B)
    (reg : RegularOn π) :
    ∃ e : V →ₗ[K] K, e ≠ 0 ∧ Weights.Stable π (LinearMap.ker e) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_ne_zero K hx
  let : Nontrivial (Module.Dual K V) := ⟨e,0,fun hh => he (by rw [hh];rfl)⟩
  obtain ⟨f,hf,hh⟩ := h.eigen_on reg.contragredient
  refine ⟨f,hf,fun b y hy => ?_⟩
  obtain ⟨c,hc⟩ := hh b⁻¹
  change (π b⁻¹⁻¹).dualMap f = _ at hc
  rw [inv_inv] at hc
  change f (π b y) = 0
  have h' : f (π b y) = c • f y := LinearMap.congr_fun hc y
  rw [h',LinearMap.mem_ker.mp hy,smul_zero]

theorem Connected.proportional (hc : G.Connected (B : Set (G.Point K)))
    (hb : G.Closed (B : Set (G.Point K))) {z : B → V} (reg : RegularVector z)
    {D : Set V} (hD : Projective.Closed K D) (hz : ∀ b, ∀ c : K, c • z b ∈ D)
    {e : V →ₗ[K] K} (he : ∀ x ∈ D, e x = 0 → x = 0)
    (hn : z 1 ≠ 0) (b : B) : ∃ c : K, z b = c • z 1 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let : I.IsPrime := hc.prime
  let R := A ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  let lift (p : B) : R →ₐ[K] K := Ideal.Quotient.liftₐ I p.val.eval
    (fun _ ha => ha _ p.property)
  have hp (u : R →ₐ[K] K) : (⟨u.comp q⟩ : G.Point K) ∈ B := by
    apply hb.test
    intro a ha
    have hq : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change u (q a) = 0
    rw [hq,map_zero]
  let point (u : R →ₐ[K] K) : B := ⟨⟨u.comp q⟩,hp u⟩
  have hpt (p : B) : point (lift p) = p := Subtype.ext (Point.ext (AlgHom.ext fun _ => rfl))
  let w (u : R →ₐ[K] K) := z (point u)
  have hw : Projective.Family w := by
    intro f
    obtain ⟨a,ha⟩ := reg f
    exact ⟨q a,fun u => ha (point u)⟩
  have h1 : w (lift 1) ≠ 0 := by simpa only [w,hpt] using hn
  have heq := hw.proportional hD (fun u c => hz (point u) c) he h1 (lift b)
  simpa only [w,hpt] using heq

end
end CharTwo.AffineGroup
