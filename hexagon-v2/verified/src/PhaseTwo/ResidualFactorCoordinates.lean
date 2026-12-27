import PhaseTwo.ResidualFactorProjector

/-!
# Regular recovery of the squared interchange coordinates and all B coordinates
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

variable {t : ℕ} {q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t} {χ : Fin t → Bˣ}

theorem evalUnits_push (q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t)
    (x : N.Point R) (δ : Fin s → Bˣ) :
    evalUnits x (pushUnits B q δ) = pushUnits R q (evalUnits x δ) :=
  pushUnits_natural q x.eval.toRingHom δ

theorem evalUnits_pow (x : N.Point R) (δ : Fin s → Bˣ) :
    evalUnits x (δ^2) = (evalUnits x δ)^2 := by
  funext i
  exact map_pow (Units.map x.eval.toRingHom.toMonoidHom) (δ i) 2

theorem units_square_injective [CharP K 2] :
    Function.Injective (fun x : Fin t → Kˣ => x^2) := by
  intro x y he
  funext i
  apply Units.ext
  apply frobenius_inj K 2
  change (x i : K)^2 = (y i : K)^2
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (congrFun he i)

theorem CharacterTuple.sq_root [CharP K 2] (e : CharacterTuple H S (q+q) (χ^2)) :
    CharacterTuple H S q χ := by
  constructor
  · intro x y
    apply units_square_injective
    change _^2 = (_*_)^2
    rw [mul_pow,← evalUnits_pow,← evalUnits_pow,← evalUnits_pow,e.mul]
  · intro x hx
    apply units_square_injective
    change _^2 = (1 : Fin t → Kˣ)^2
    rw [one_pow,← evalUnits_pow,e.kills x hx]
  intro z
  apply units_square_injective
  change _^2 = _^2
  rw [← evalUnits_pow,e.torus,pushUnits_add,sq]

theorem Difference.projector [Infinite K] {δ : Fin s → Bˣ} (hd : Difference S θ δ)
    (f : Factors H S θ) (sep : N.separating) (q : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t) :
    CharacterTuple H S (q+q) (pushUnits B q δ) := by
  constructor
  · intro x y
    rw [evalUnits_push,evalUnits_push,evalUnits_push,hd.mul f sep,map_mul]
  · intro x hx
    have he : evalUnits x δ = 1 := by
      apply S.splitMap_closed.1 K
      rw [hd,torusDifference,f.fixed x hx,inv_mul_cancel,map_one]
    rw [evalUnits_push,he,map_one]
  intro z
  have he : evalUnits (S.τ z) δ = z^2 := by
    apply S.splitMap_closed.1 K
    rw [hd,torusDifference,f.inverse _ ⟨z,rfl⟩,inv_inv,map_pow,S.splitMap_ground,sq]
  rw [evalUnits_push,he,map_pow,pushUnits_add,sq]

structure FactorUnits (c : CocharacterForm F w π ρ) (H : Subgroup (N.Point K)) (S : N.Torus s) where
  first : Fin (a_w w) → Bˣ
  second : Fin (s-a_w w) → Bˣ
  first_spec : CharacterTuple H S (selectOne c.split + selectOne c.split) first
  second_spec : CharacterTuple H S (selectTwo c.split) second

theorem factor_units [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K B]
    (red : N.Reductive) (z : TorusPosition F w π U S θ)
    (h : Anti F w n hs) (p : Plus F w n hρ) (f : Factors H S θ)
    (c : CocharacterForm F w π ρ) : Nonempty (FactorUnits c H S) := by
  have sep := N.separating_of_smooth red.smooth
  obtain ⟨δ,hδ⟩ := f.difference sep
  choose v hv using hδ.b_square c z h p f red
  refine ⟨⟨_,v,hδ.projector f sep (selectOne c.split),CharacterTuple.sq_root ?_⟩⟩
  have he : v^2 = pushUnits B (selectTwo c.split) δ := funext hv
  rw [he]
  exact hδ.projector f sep _

variable [Infinite K] {c : CocharacterForm F w π ρ}

theorem FactorUnits.recover (d : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ)
    (m : (Hull.scheme (fixed θ)).Point R) :
    evalUnits (c.factor U θ a b m) d.first = a^2 ∧
    evalUnits (c.factor U θ a b m) d.second = b := by
  rw [d.first_spec.factor sep z,d.second_spec.factor sep z,pushUnits_add,sq]
  have he := (c.splitUnits R).apply_symm_apply (a,b)
  rw [c.splitUnits_apply] at he
  exact ⟨congrArg (fun q => q.1*q.1) he,congrArg Prod.snd he⟩

end
end PhaseTwo.Residual

