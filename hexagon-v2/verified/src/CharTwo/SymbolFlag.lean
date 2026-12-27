import CharTwo.SymbolBigCell
import CharTwo.WeightSplitting

/-!
# The ordinary height filtration of a group with a chosen flag

The regular representation on the group coordinate algebra is rational
by its coproduct. Its weight decomposition, the unit and addition laws,
and the normalization of each unipotent set use the given torus chart
and the actual positive and negative Borel subgroups.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def rightRegular : G.AlgebraAction A where
  ρ := G.Δ
  one := by
    intro R _ _ p
    change ((⟨p⟩ : G.Point R) * 1).eval = p
    rw [mul_one]
  mul := by
    intro R _ _ p g h
    change ((⟨p⟩ : G.Point R) * (g*h)).eval = ((⟨p⟩ : G.Point R) * g * h).eval
    rw [mul_assoc]

theorem rightRegular_points : Representation.onPoints G.rightRegular.rep = G.regularR := by
  ext g a
  rw [AlgebraAction.act_rep]
  rfl

variable {G}

theorem unipotents_one (B : Subgroup (G.Point K)) : 1 ∈ unipotents B :=
  ⟨B.one_mem,0,one_pow _⟩

theorem unipotents_inv {B : Subgroup (G.Point K)} {g : G.Point K}
    (h : g ∈ unipotents B) : g⁻¹ ∈ unipotents B := by
  obtain ⟨hg,n,hn⟩ := h
  exact ⟨B.inv_mem hg,n,by rw [inv_pow,hn,inv_one]⟩

theorem unipotents_conj {B C : Subgroup (G.Point K)} {t g : G.Point K}
    (hg : g ∈ unipotents B) (ht : t⁻¹*g*t ∈ C) : t⁻¹*g*t ∈ unipotents C := by
  obtain ⟨-,n,hn⟩ := hg
  refine ⟨ht,n,?_⟩
  have he := map_pow (MulAut.conj t⁻¹) g (2^n)
  rw [hn,map_one,MulAut.conj_apply,inv_inv] at he
  exact he.symm

namespace Flag
variable (F : G.Flag)

theorem torus_plus : F.T.τ.range ≤ F.plus := by rw [← F.opposite]; exact inf_le_left

theorem torus_minus : F.T.τ.range ≤ F.minus := by rw [← F.opposite]; exact inf_le_right

theorem normalize {t u : G.Point K} (ht : t ∈ F.T.τ.range) (hu : u ∈ F.U) :
    t⁻¹*u*t ∈ F.U :=
  unipotents_conj hu (F.plus.mul_mem (F.plus.mul_mem (F.plus.inv_mem (F.torus_plus ht)) hu.1)
    (F.torus_plus ht))

theorem normalize_minus {t u : G.Point K} (ht : t ∈ F.T.τ.range) (hu : u ∈ F.Uminus) :
    t⁻¹*u*t ∈ F.Uminus :=
  unipotents_conj hu (F.minus.mul_mem (F.minus.mul_mem (F.minus.inv_mem (F.torus_minus ht)) hu.1)
    (F.torus_minus ht))

namespace Data
variable {F} (d : F.Data)
section
variable [Infinite K]

theorem regular_split : d.weights.Split G.regularL := by
  have h := d.split G.rightRegular.rep
  rw [G.rightRegular_points] at h
  exact h.image G.σ.toLinearMap (fun t _ => G.regular_inv' t) G.involutive.surjective

theorem unitLaws : d.weights.UnitLaws where
  torus := F.T.τ.range.one_mem
  upper := unipotents_one F.plus
  lower := unipotents_one F.minus
  χ := by
    intro i
    change F.T.χ i 1 = 1
    rw [← F.T.τ.map_one,F.T.χ_apply,character_one,Units.val_one]

def sumLaw : d.weights.SumLaw where
  join p := p.1+p.2
  χ := by
    rintro ⟨i,j⟩ _ ⟨t,rfl⟩
    change F.T.χ (i+j) (F.T.τ t) = F.T.χ i (F.T.τ t) * F.T.χ j (F.T.τ t)
    rw [F.T.χ_apply,F.T.χ_apply,F.T.χ_apply,character_add,Units.val_mul]
  ht p := (d.height_add _ _).le

end

/-- The torus action of an involutive representative of the chosen
longest Weyl element. -/
structure Representative (d : F.Data) where
  n : G.Point K
  inv : n⁻¹ = n
  opposite : ∀ g, g ∈ F.plus ↔ n⁻¹*g*n ∈ F.minus
  acts : ∀ t, ∃ t', n⁻¹*F.T.τ t*n = F.T.τ t' ∧
    ∀ a, character (d.w₀ a) t = character a t'

namespace Representative
variable {d} (w : d.Representative)

theorem upper {u : G.Point K} (hu : u ∈ F.U) : w.n*u*w.n ∈ F.Uminus := by
  have h := unipotents_conj hu ((w.opposite u).mp hu.1)
  rwa [w.inv] at h

theorem torus {t : G.Point K} (ht : t ∈ F.T.τ.range) :
    w.n*t⁻¹*w.n ∈ F.T.τ.range := by
  obtain ⟨u,hu⟩ := MonoidHom.mem_range.mp (F.T.τ.range.inv_mem ht)
  obtain ⟨v,hv,_⟩ := w.acts u
  rw [w.inv,hu] at hv
  exact ⟨v,hv.symm⟩

theorem character_opposition {t : G.Point K} (ht : t ∈ F.T.τ.range) (i : F.P) :
    F.T.χ i (w.n*t⁻¹*w.n) = F.T.χ (-d.w₀ i) t := by
  obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp ht
  obtain ⟨v,hv,he⟩ := w.acts u⁻¹
  rw [w.inv,map_inv] at hv
  rw [hv,F.T.χ_apply,F.T.χ_apply,← he,character_inv,character_neg]

include w in
theorem involution [Infinite K] (a : F.P) : d.w₀ (d.w₀ a) = a := by
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
  obtain ⟨u,hu,he⟩ := w.acts t
  obtain ⟨v,hv,hf⟩ := w.acts u
  have hn : w.n*w.n = 1 := by simpa only [w.inv] using inv_mul_cancel w.n
  have heq : v = t := by
    apply F.T.injective
    rw [← hv,← hu,w.inv,← mul_assoc,← mul_assoc,hn,one_mul,mul_assoc,hn,mul_one]
  exact ht (by rw [he,hf,heq])

end Representative
end Data
end Flag
end
end CharTwo.AffineGroup
