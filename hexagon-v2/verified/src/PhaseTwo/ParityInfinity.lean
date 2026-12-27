import PhaseTwo.ParityPlaces
import PhaseTwo.ParityBranch
import ExtensionA204.ChowObstruction

/-!
# Even residue degree at a pole

After a simultaneous rescaling at a closed point, the linear term
disappears in the residue field. We may then use the verified
anisotropic-form obstruction for the projective boundary.
-/
namespace PhaseTwo.Parity
noncomputable section
open CharTwo.ExtensionA204.ChowObstruction
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {F B L : Type} [Field F] [CommRing B] [Algebra F B] [Field L]
    [Algebra B L] [Algebra F L] [IsScalarTower F B L] {a b : F}

theorem scaled_equation (O : Subalgebra B L) (s : Fin 4 → L) (hs : threefold a b s = 0)
    (d : O) (y : Fin 4 → O) (hy : ∀ i, (y i).val = d.val * s i) :
    y 0 ^ 2 + algebraMap B O (algebraMap F B a) * y 1 ^ 2 +
      algebraMap B O (algebraMap F B b) * y 2 ^ 2 +
      algebraMap B O (algebraMap F B (a * b)) * y 3 ^ 2 + d * y 0 = 0 := by
  have H (x : F) : (algebraMap B O (algebraMap F B x)).val = algebraMap F L x :=
    (IsScalarTower.algebraMap_apply F B L x).symm
  apply Subtype.ext
  simp only [Subalgebra.coe_add,Subalgebra.coe_pow,Subalgebra.coe_mul,Subalgebra.coe_zero,H,hy]
  rw [← mul_zero (d.val ^ 2),← hs]
  unfold threefold
  ring

theorem residue_even_of_pole [CharP F 2] [IsDedekindDomain B] [IsFractionRing B L]
    (ha : PurelyInsepQuadFormAniso a b) (P : Ideal B) [P.IsMaximal] (hP : P ≠ ⊥)
    [Module.Finite F (B ⧸ P)] (s : Fin 4 → L) (hs : threefold a b s = 0)
    (hp : ¬ ∀ i, s i ∈ Place L P) : Even (Module.finrank F (B ⧸ P)) := by
  let O := Place L P
  let : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP O
  obtain ⟨d,y,hd,hy,i,hi⟩ := projective_coordinates O s hp
  let := Ideal.Quotient.field P
  let r := residue L P
  have hr : r d = 0 := (residue_vanish L P d).mp hd
  apply chowThreefold_infinity_no_odd_degree_point ha (r ∘ y)
  · intro hz
    have hzi : r (y i) = 0 := congrFun hz i
    rw [hi,map_one] at hzi
    exact one_ne_zero hzi
  · have h := congrArg r (scaled_equation O s hs d y hy)
    have he (x : B) : r (algebraMap B O x) = Ideal.Quotient.mk P x := residue_map L P x
    simp only [map_add,map_pow,map_mul,map_zero,he,hr,zero_mul,add_zero] at h
    rw [map_mul]
    exact h

theorem Curve.local_coordinates {A : Type} [CommRing A] [Algebra F A]
    [Algebra A L] [IsScalarTower F A L] (c : Curve a b A)
    (O : Subalgebra B L) (ht : algebraMap A L c.t ∈ O)
    (hs : ∀ i, algebraMap A L (c.s i) ∈ O) (x : A) : algebraMap A L x ∈ O :=
  c.generate ((O.restrictScalars F).comap (IsScalarTower.toAlgHom F A L)) ht hs x

end
end PhaseTwo.Parity
