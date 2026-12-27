import PhaseTwo.CoverSquare

/-!
# Finite projections of the connected reduced fibre product
-/
namespace PhaseTwo.Cover
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open _root_.PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {W : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {p : W.Hom Y} {q : W.Hom Z}

open Algebra.TensorProduct

theorem projection_finite {a : A →ₐ[K] B} {b : A →ₐ[K] C} {f : B →ₐ[K] D} {g : C →ₐ[K] D}
    (hc : f.comp a = g.comp b) (hs : Function.Surjective (productMap f g))
    (hb : b.toRingHom.Finite) : f.toRingHom.Finite := by
  let := b.toAlgebra
  let := f.toAlgebra
  let : Module.Finite A C := hb
  obtain ⟨s,hs',he⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := A) (M := C))
  let T := Submodule.span B (g '' s)
  have h (c : C) : g c ∈ T := by
    have hmem : c ∈ Submodule.span A s := by rw [he]; exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
    | zero => rw [map_zero]; exact T.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul u x _ hx =>
      have e : f (a u) = g (b u) := DFunLike.congr_fun hc u
      change g (b u * x) ∈ T
      rw [map_mul,← e]
      exact T.smul_mem (a u) hx
  change Module.Finite B D
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨g '' s,hs'.image _,top_unique ?_⟩)
  intro d hd
  clear hd
  obtain ⟨t,rfl⟩ := hs d
  change productMap f g t ∈ T
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact T.add_mem hx hy
  | tmul u v => rw [productMap_apply_tmul]; exact T.smul_mem u (h v)

theorem generate (π : Y.Hom G) (ρ : Z.Hom G) :
    Function.Surjective (productMap (left π ρ).pull (right π ρ).pull) := by
  let H := component π ρ
  have he : productMap (left π ρ).pull (right π ρ).pull = Hull.π H := by
    apply Algebra.TensorProduct.ext'
    intro x y
    rw [productMap_apply_tmul]
    change Hull.π H (x ⊗ₜ[K] (1 : C)) * Hull.π H ((1 : B) ⊗ₜ[K] y) = _
    rw [← map_mul,tmul_mul_tmul,mul_one,one_mul]
  rw [he]
  exact Hull.onto _

theorem generate_comm (f : B →ₐ[K] D) (g : C →ₐ[K] D) (h : Function.Surjective (productMap f g)) :
    Function.Surjective (productMap g f) := by
  have he : productMap g f = (productMap f g).comp (Algebra.TensorProduct.comm K C B).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro c b
    change _ = productMap f g (b ⊗ₜ[K] c)
    rw [productMap_apply_tmul,productMap_apply_tmul,mul_comm]
  rw [he]
  exact h.comp (Algebra.TensorProduct.comm K C B).surjective

theorem left_finite (hρ : CentralIsogeny ρ) : (left π ρ).pull.toRingHom.Finite :=
  projection_finite (a := π.pull) (b := ρ.pull) (congrArg Hom.pull (square π ρ))
    (generate π ρ) hρ.finite

theorem right_finite (hπ : CentralIsogeny π) : (right π ρ).pull.toRingHom.Finite :=
  projection_finite (a := ρ.pull) (b := π.pull) (congrArg Hom.pull (square π ρ).symm)
    (generate_comm _ _ (generate π ρ)) hπ.finite

end
end PhaseTwo.Cover
