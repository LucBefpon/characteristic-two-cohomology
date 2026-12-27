import PhaseTwo.ToralField

/-! # Bounding the generic degree by a binary lattice quotient -/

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
    {t : Fin r → Tˣ}

def Known (L : Subalgebra K T) (t : Fin r → Tˣ) (V : Submodule (ZMod 2) (Fin r → ZMod 2)) : Prop :=
  ∀ x ∈ V, ∃ a, reduce a = x ∧ Recovered L (word t a).val

theorem words_degree [IsDomain T] (j : T →+* H)
    (h : Generates L t) (hi : Function.Injective j) (hj : ∀ z : H, ∃ a b, z = j a / j b)
    (hl : ∀ z ∈ L, ∃ c : E, algebraMap E H c = j z)
    (hsq : ∀ z : T, z^2 ∈ L) {V : Submodule (ZMod 2) (Fin r → ZMod 2)} (hv : Known L t V) :
    finrank E H * 2 ^ finrank (ZMod 2) V ≤ 2 ^ r := by
  classical
  let Q := (Fin r → ZMod 2) ⧸ V
  let := Fintype.ofFinite Q
  choose lift hlift using fun x : Q => V.mkQ_surjective x
  choose lift' hlift' using fun x : Q => reduce_surjective (lift x)
  let b := fun q => j (word t (lift' q)).val
  have he : Submodule.span E (Set.range b) = ⊤ := by
    apply top_unique
    rw [← words_span j h hj hl hsq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let q : Q := V.mkQ (reduce a)
    have h₁ : reduce (a - lift' q) ∈ V := by
      rw [← V.ker_mkQ,LinearMap.mem_ker,reduce_sub,hlift',map_sub,hlift,sub_self]
    obtain ⟨u,hu,hrec⟩ := hv _ h₁
    obtain ⟨c,hc⟩ := Recovered.field j hi hl (hrec.congr hsq hu)
    have hh : j (word t a).val = c • b q := by
      rw [Algebra.smul_def,hc,show b q = j (word t (lift' q)).val from rfl,
        ← map_mul,← Units.val_mul,← word_add,sub_add_cancel]
    change j (word t a).val ∈ Submodule.span E (Set.range b)
    rw [hh]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,rfl⟩)
  have hbound := finrank_range_le_card (R := E) b
  rw [Set.finrank,he,finrank_top,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at hbound
  have hn : finrank (ZMod 2) Q + finrank (ZMod 2) V = r := by
    unfold Q
    rw [V.finrank_quotient_add_finrank,finrank_pi,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hbound).trans (by rw [← pow_add,hn])

theorem degree_bound [IsDomain R] [IsDomain T] (f : R →ₐ[K] T) (hf : Function.Injective f)
    (hL : L ≤ f.range) (h : Generates L t) (hsq : ∀ z : T, z^2 ∈ L)
    {V : Submodule (ZMod 2) (Fin r → ZMod 2)} (hv : Known L t V) :
    degree f.toRingHom hf * 2 ^ finrank (ZMod 2) V ≤ 2 ^ r := by
  let j := algebraMap T (FractionRing T)
  let i := fieldMap f.toRingHom hf
  let := i.toAlgebra
  have hj (z : FractionRing T) : ∃ a b, z = j a / j b := by
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective T z
    exact ⟨a,b,he.symm⟩
  have hl (z) (hz : z ∈ L) : ∃ c : FractionRing R, algebraMap _ (FractionRing T) c = j z := by
    obtain ⟨a,rfl⟩ := hL hz
    exact ⟨algebraMap R _ a,fieldMap_apply f.toRingHom hf a⟩
  exact words_degree j h (IsFractionRing.injective T _) hj hl hsq hv

end
end PhaseTwo.Toral
