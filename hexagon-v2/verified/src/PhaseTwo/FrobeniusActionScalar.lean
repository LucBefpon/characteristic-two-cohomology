import PhaseTwo.FrobeniusActionImage

/-!
# Relative Frobenius and arbitrary extension of the ground field

On functions, both routes to the extended twist land in the same
subalgebra of the extended coordinate ring. The comparison is therefore
intrinsic, even for inseparable or transcendental extensions.
-/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

omit [CharP K 2] [CharP L 2] in
theorem scalar_injective (f : G.Hom H) (hi : Function.Injective f.pull) :
    Function.Injective (f.scalarExtension L).pull := by
  have h (x : L ⊗[K] B) :
      (f.scalarExtension L).pull x = f.pull.toLinearMap.baseChange L x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul c b => rw [Hom.scalarExtension_pull,LinearMap.baseChange_tmul]; rfl
  intro x y he
  rw [h,h] at he
  exact Representation.injective_test L (f := f.pull.toLinearMap) hi he

theorem scalar_image (G : AffineGroup K A) :
    (G.extendField L).relativeFrobenius.pull.range =
      (G.relativeFrobenius.scalarExtension L).pull.range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z,rfl⟩ := (AlgHom.mem_range _).mp hx
    clear hx
    let P := (G.relativeFrobenius.scalarExtension L).pull.range
    induction z using Relative.induction L (L ⊗[K] A) with
    | hg x =>
      rw [relativeFrobenius_gen]
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [add_sq L]; exact P.add_mem hx hy
      | tmul c a =>
        apply (AlgHom.mem_range _).mpr
        refine ⟨(c^2) ⊗ₜ[K] Relative.gen K A a,?_⟩
        rw [Hom.scalarExtension_pull,relativeFrobenius_gen,Algebra.TensorProduct.tmul_pow]
    | ha x y hx hy => rw [map_add]; exact P.add_mem hx hy
    | hs c x hx => rw [map_smul]; exact P.smul_mem hx c
  intro x hx
  obtain ⟨z,rfl⟩ := (AlgHom.mem_range _).mp hx
  clear hx
  let P := (G.extendField L).relativeFrobenius.pull.range
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact P.add_mem hx hy
  | tmul c z =>
    rw [Hom.scalarExtension_pull]
    induction z using Relative.induction K A generalizing c with
    | hg a =>
      rw [relativeFrobenius_gen]
      apply (AlgHom.mem_range _).mpr
      refine ⟨c • Relative.gen L (L ⊗[K] A) ((1 : L) ⊗ₜ[K] a),?_⟩
      rw [map_smul,relativeFrobenius_gen,Algebra.TensorProduct.tmul_pow,one_pow,
        TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    | ha x y hx hy => rw [map_add,TensorProduct.tmul_add]; exact P.add_mem (hx c) (hy c)
    | hs k x hx => rw [map_smul,← TensorProduct.smul_tmul]; exact hx _

variable [Algebra.FiniteType K A]

def baseIso (s : G.Smooth) :
    (G.extendField L).frobeniusTwist.Isomorphism (G.frobeniusTwist.extendField L) :=
  (image_iso (G.extendField L).relativeFrobenius (G.relativeFrobenius.scalarExtension L)
    ((G.extendField L).relativeFrobenius_injective (s.extendField L))
    (scalar_injective L _ (G.relativeFrobenius_injective s)) (scalar_image L G)).choose

theorem baseIso_comp (s : G.Smooth) :
    (baseIso (G := G) L s).hom.comp (G.extendField L).relativeFrobenius =
      G.relativeFrobenius.scalarExtension L :=
  (image_iso (G.extendField L).relativeFrobenius (G.relativeFrobenius.scalarExtension L)
    ((G.extendField L).relativeFrobenius_injective (s.extendField L))
    (scalar_injective L _ (G.relativeFrobenius_injective s)) (scalar_image L G)).choose_spec

theorem baseIso_pull (s : G.Smooth) (x : L ⊗[K] Relative.Twist K A) :
    (G.extendField L).relativeFrobenius.pull ((baseIso (G := G) L s).hom.pull x) =
      (G.relativeFrobenius.scalarExtension L).pull x :=
  congrArg (fun f : (G.extendField L).Hom (G.frobeniusTwist.extendField L) => f.pull x)
    (baseIso_comp (G := G) L s)

theorem baseIso_gen (s : G.Smooth) (a : A) :
    (baseIso (G := G) L s).hom.pull ((1 : L) ⊗ₜ[K] Relative.gen K A a) =
      Relative.gen L (L ⊗[K] A) ((1 : L) ⊗ₜ[K] a) := by
  apply (G.extendField L).relativeFrobenius_injective (s.extendField L)
  rw [baseIso_pull,Hom.scalarExtension_pull,relativeFrobenius_gen,
    relativeFrobenius_gen,Algebra.TensorProduct.tmul_pow,one_pow]

end PhaseTwo.FrobeniusAction
