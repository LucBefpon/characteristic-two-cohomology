import PhaseTwo.ToralLaurent

/-! # A spanning set of Laurent monomials in the fraction field -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B}
  {D : M.Flag} {dM : D.Data} {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] {r : ℕ}
open CharTwo.Degree


variable {E H : Type} [Field E] [Field H] [Algebra E H] {L : Subalgebra K T}
    {t : Fin r → Tˣ} (j : T →+* H)

theorem span_mul (E : Type) [Field E] [Algebra E H] {I : Type} (b : I → H)
    (hm : ∀ i k, b i * b k ∈ Set.range b) {x y : H}
    (hx : x ∈ Submodule.span E (Set.range b)) (hy : y ∈ Submodule.span E (Set.range b)) :
    x*y ∈ Submodule.span E (Set.range b) := by
  let V := Submodule.span E (Set.range b)
  apply Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ V) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨i,rfl⟩ ⟨k,rfl⟩
    exact Submodule.subset_span (hm i k)
  · intro y _; rw [zero_mul]; exact V.zero_mem
  · intro x _; rw [mul_zero]; exact V.zero_mem
  · intro x y z _ _ _ h k; rw [add_mul]; exact V.add_mem h k
  · intro x y z _ _ _ h k; rw [mul_add]; exact V.add_mem h k
  · intro c x y _ _ h; rw [smul_mul_assoc]; exact V.smul_mem _ h
  intro c x y _ _ h; rw [mul_smul_comm]; exact V.smul_mem _ h

theorem words_span (h : Generates L t)
    (hj : ∀ z : H, ∃ a b, z = j a / j b)
    (hl : ∀ z ∈ L, ∃ c : E, algebraMap E H c = j z)
    (hsq : ∀ z : T, z^2 ∈ L) :
    Submodule.span E (Set.range fun a => j (word t a).val) = ⊤ := by
  let b := fun a => j (word t a).val
  let V := Submodule.span E (Set.range b)
  have hb (a) : b a ∈ V := Submodule.subset_span ⟨a,rfl⟩
  have h₁ : (1 : H) ∈ V := by
    simpa only [b,word_zero,Units.val_one,map_one] using hb 0
  have hm (i k) : b i * b k ∈ Set.range b :=
    ⟨i+k,by rw [show b (i+k) = _ from rfl]; simp only [b,word_add,Units.val_mul,map_mul]⟩
  have he (z) (hz : z ∈ L) : j z ∈ V := by
    obtain ⟨c,hc⟩ := hl z hz
    simpa only [Algebra.smul_def,hc,mul_one] using V.smul_mem c h₁
  let P : Subalgebra K T :=
    { carrier := {x | j x ∈ V}
      zero_mem' := by change j 0 ∈ V; rw [map_zero]; exact V.zero_mem
      one_mem' := by change j 1 ∈ V; rw [map_one]; exact h₁
      add_mem' := by
        intro x y hx hy
        change j (x+y) ∈ V
        rw [map_add]
        exact V.add_mem hx hy
      mul_mem' := by
        intro x y hx hy
        change j (x*y) ∈ V
        rw [map_mul]
        exact span_mul E b hm hx hy
      algebraMap_mem' := fun k => he _ (L.algebraMap_mem k) }
  have hp : ∀ z, j z ∈ V := h P (fun _ hz => he _ hz) hb
  apply top_unique
  intro z _
  obtain ⟨a,d,rfl⟩ := hj z
  obtain ⟨c,hc⟩ := hl _ (hsq d)
  have hz : j a / j d = c⁻¹ • j (a*d) := by
    rw [Algebra.smul_def,map_inv₀,hc,map_pow,map_mul]
    by_cases hd : j d = 0
    · rw [hd,div_zero,mul_zero,mul_zero]
    field_simp
  rw [hz]
  exact V.smul_mem _ (hp _)

theorem Recovered.field (hj : Function.Injective j)
    (hl : ∀ z ∈ L, ∃ c : E, algebraMap E H c = j z)
    {x : T} (hx : Recovered L x) : ∃ c : E, algebraMap E H c = j x := by
  obtain ⟨b,hb,hne,hh⟩ := hx
  obtain ⟨a,ha⟩ := hl _ hh
  obtain ⟨c,hc⟩ := hl _ hb
  exact ⟨a/c,by rw [map_div₀,ha,hc,map_mul,mul_div_cancel_right₀ _ ((map_ne_zero_iff j hj).mpr hne)]⟩

end
end PhaseTwo.Toral
