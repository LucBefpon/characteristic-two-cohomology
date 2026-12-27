import CharTwo.SymbolIndexFlags
import CharTwo.SymbolIndexRetraction

/-!
# Induction from the full opposite Borel

The right character extends uniquely from the torus. It is regular,
and the separate transformation laws in the comparison theorem are
equivalent to the full Borel law on all regular functions.
-/

namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem regular_range_iff {f : G.Point K → K} :
    f ∈ G.regular.toLinearMap.range ↔ G.Regular f := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨1,fun _ => a,fun _ => 1,fun g => ?_⟩
    simp only [Fin.sum_univ_one,one_mul]
    rfl
  · intro h
    obtain ⟨a,ha⟩ := h.represent
    exact ⟨a,funext (fun x => (ha x).symm)⟩

namespace Flag
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] {F : G.Flag}

def negativeTorus (F : G.Flag) : TorusPoints K F.rank →* F.minus :=
  F.T.τ.codRestrict F.minus (fun _ => F.torus_minus ⟨_,rfl⟩)

namespace Data
variable (d : F.Data) (red : G.Reductive) (a : F.P)

/-- The unique character of the negative Borel extending the given weight. -/
def oppositeCharacter : F.minus →* Kˣ where
  toFun b := character a (Torus.projection (d.halves red).2 b)
  map_one' := by rw [map_one,character_one]
  map_mul' _ _ := by rw [map_mul,character_mul]

theorem oppositeCharacter_regular :
    ∃ z : A, ∀ b : F.minus, b.val.eval z = (d.oppositeCharacter red a b : K) := by
  obtain ⟨z,hz⟩ := F.T.character_regular a
  exact ⟨F.T.diagonal_split.proj 0 z,fun b =>
    (Torus.projection_function (d.halves red).2 b z).trans (hz _)⟩

theorem oppositeCharacter_torus (t : TorusPoints K F.rank) :
    d.oppositeCharacter red a (F.negativeTorus t) = character a t := by
  exact congrArg (character a) (Torus.projection_apply (d.halves red).2 (F.negativeTorus t)
    t (F.T.rising _).one_mem (by rw [mul_one]; rfl))

theorem oppositeCharacter_unipotent (b : F.minus) (hb : b.val ∈ F.Uminus) :
    d.oppositeCharacter red a b = 1 := by
  rw [(d.radicals red).2] at hb
  change character a _ = 1
  rw [(Torus.projection_kernel (d.halves red).2 b).mpr hb,character_one]

theorem oppositeCharacter_unique (χ : F.minus →* Kˣ)
    (h : ∀ t, χ (F.negativeTorus t) = character a t) : χ = d.oppositeCharacter red a := by
  apply MonoidHom.ext
  intro b
  obtain ⟨u,hu,e⟩ := Torus.projection_spec (d.halves red).2 b
  let t := Torus.projection (d.halves red).2 b
  let v : F.minus := ⟨u,by rw [(d.halves red).2]; exact F.T.rising_half _ hu⟩
  have hv : χ v = 1 := by
    obtain ⟨n,hn⟩ := F.T.rising_unipotent hu
    have he : χ v ^ (2^n : ℕ) = 1 := by
      rw [← map_pow,show v ^ (2^n : ℕ) = 1 from Subtype.ext hn,map_one]
    apply Units.ext
    apply iterateFrobenius_inj K 2 n
    rw [iterateFrobenius_def,← Units.val_pow_eq_pow_val,he,Units.val_one,map_one]
  have he : F.negativeTorus t * v = b := Subtype.ext e
  exact (congrArg χ he.symm).trans (by rw [map_mul,h,hv,mul_one]; rfl)

/-- The sign convention for induction is f(gb⁻¹) = λ(b) f(g). -/
theorem nabla_iff_borel {f : G.Point K → K} :
    f ∈ d.nabla a ↔ G.Regular f ∧
      ∀ (g : G.Point K) (b : F.minus), f (g*b.val⁻¹) = (d.oppositeCharacter red a b : K)*f g := by
  constructor
  · intro hf
    refine ⟨regular_range_iff.mp hf.1,fun g b => ?_⟩
    obtain ⟨u,hu,he⟩ := Torus.projection_spec (d.halves red).2 b
    let t := Torus.projection (d.halves red).2 b
    have hm : u ∈ F.Uminus := by rw [(d.radicals red).2]; exact hu
    change F.T.τ t * u = b.val at he
    rw [← he,mul_inv_rev,← mul_assoc,hf.2.2 _ _ (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩),
      hf.2.1 _ _ hm]
    change F.T.χ a (F.T.τ t) * f g = (character a t : K) * f g
    rw [Torus.χ_apply]
  · rintro ⟨hf,h⟩
    refine ⟨regular_range_iff.mpr hf,fun g u hu => ?_,fun g t ht => ?_⟩
    · let v : F.minus := ⟨u,hu.1⟩
      exact (h g v).trans (by rw [d.oppositeCharacter_unipotent red a v hu,Units.val_one,one_mul])
    · obtain ⟨s,rfl⟩ := ht
      change f (g*(F.T.τ s)⁻¹) = F.T.χ a (F.T.τ s) * f g
      exact (h g (F.negativeTorus s)).trans (by rw [d.oppositeCharacter_torus,Torus.χ_apply])

end Data
end Flag
end
end CharTwo.AffineGroup
