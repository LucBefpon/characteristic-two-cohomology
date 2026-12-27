import PhaseTwo.ChartSection
import PhaseTwo.ChartAmbient

/-!
# The diagonal product as a locally closed subscheme of the two-sided chart
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

open MvPolynomial
variable {r : ℕ} {T : N.Torus r} {ι : Type} (d : Frame T)
    (f : N.rightInvariants T.τ.range →ₐ[K] C)

variable {d f}
namespace Coordinates

variable (l : Coordinates d f ι)


def immersion : MvPolynomial (ι ⊕ ι) B →ₐ[K] Piece d f ι :=
  parcel l.b (outer d f) (outer d f)

def denominator (d : Frame T) (ι : Type) : MvPolynomial (ι ⊕ ι) B :=
  MvPolynomial.C (d.disc.val * ∏ k, d.u k)

theorem constant (b : B) : l.immersion (MvPolynomial.C b) = l.b.eval b := poly_C _ _ _

theorem first (i : ι) : l.immersion (X (Sum.inl i)) = outer d f i := poly_X _ _ _

theorem pulled (b : N.rightInvariants T.τ.range) :
    l.immersion (MvPolynomial.C b.val) = baseMap d f ι (f b) := by
  rw [l.constant]
  exact DFunLike.congr_fun l.proj b

theorem denom : l.immersion (denominator d ι) = embed d f ι (divisor d f ι) := by
  rw [denominator,map_mul,map_prod,map_mul,map_prod,l.pulled]
  change _ = embed d f ι (MvPolynomial.C (f d.disc) * ∏ k, (1 + X (Sum.inr k)))
  rw [map_mul,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [l.constant,l.torus]
  rfl

theorem covers (hf : Function.Surjective f) :
    Covers l.immersion (denominator d ι) := by
  apply covers_of_range l.denom
  have hx (j : ι ⊕ Fin r) : embed d f ι (X j) ∈ l.immersion.range := by
    cases j with
    | inl i => exact ⟨X (Sum.inl i),l.first i⟩
    | inr k =>
      refine ⟨MvPolynomial.C (d.u k) - 1,?_⟩
      change l.immersion _ = _
      rw [map_sub,map_one,l.constant,l.torus,innerValue,map_add,map_one,add_sub_cancel_left]
  rintro _ ⟨p,rfl⟩
  change embed d f ι p ∈ l.immersion.range
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨a,rfl⟩ := hf c
    exact ⟨MvPolynomial.C a.val,l.pulled a⟩
  | add p q hp hq => rw [map_add]; exact l.immersion.range.add_mem hp hq
  | mul_X p j hp => rw [map_mul]; exact l.immersion.range.mul_mem hp (hx j)

theorem center_at [Infinite K] {p : C →ₐ[K] K}
    (hp : p.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) :
    (mark hp d ι).comp l.immersion = center N ι := by
  have he : Point.extend (mark hp d ι) l.b = 1 := by
    apply coord_unique
    · rw [← AlgHom.comp_assoc,baseMap,← AlgHom.comp_assoc,mark_embed,originAt,
        poly_constants,hp]
      rfl
    intro k
    rw [Point.one_eval,d.u_one,map_one,innerValue,← AlgHom.comp_apply,mark_embed,
      originAt,map_add,map_one,poly_X,Pi.zero_apply,add_zero]
  have hz : mark hp d ι ∘ outer d f = 0 := by
    ext i
    rw [Function.comp_apply,outer,← AlgHom.comp_apply,mark_embed,originAt,poly_X]
    rfl
  rw [immersion,comp_parcel,he,hz,center]

theorem lift [Infinite K] (b : N.Point R) (x : ι → R) (w : C →ₐ[K] R)
    (hw : b.eval.comp (N.rightInvariants T.τ.range).val = w.comp f)
    (hd : IsUnit (parcel b x x (denominator d ι))) :
    ∃ z : Piece d f ι →ₐ[K] R, z.comp l.immersion = parcel b x x ∧ z.comp (baseMap d f ι) = w := by
  let v : Space ι r C →ₐ[K] R := poly w (Sum.elim x (fun k => b.eval (d.u k) - 1))
  have hv (k : Fin r) : v (1 + X (Sum.inr k)) = b.eval (d.u k) := by
    rw [map_add,map_one,show v (X _) = _ from poly_X _ _ (Sum.inr k)]
    exact add_sub_cancel _ _
  have hu : IsUnit (v (divisor d f ι)) := by
    rw [denominator,parcel,poly_C] at hd
    rw [map_mul,map_prod] at hd
    rw [divisor,map_mul,map_prod,show v (MvPolynomial.C _) = _ from poly_C _ _ (f d.disc),
      show w (f d.disc) = b.eval d.disc.val from DFunLike.congr_fun hw.symm _]
    simpa only [hv] using hd
  let z := awayLiftAlgHom v hu
  have hze : z.comp (embed d f ι) = v := loc_eval hu
  have hzb : z.comp (baseMap d f ι) = w := by
    rw [baseMap,← AlgHom.comp_assoc,hze]
    exact poly_constants _ _
  have h₁ : Point.extend z l.b = b := by
    refine coord_unique l z b (by rw [← AlgHom.comp_assoc,hzb,hw]) (fun k => ?_)
    rw [innerValue,← AlgHom.comp_apply,hze,hv]
  have h₂ : z ∘ outer d f = x := by
    ext i
    rw [Function.comp_apply,outer,← AlgHom.comp_apply,hze]
    exact poly_X _ _ _
  exact ⟨z,by rw [immersion,comp_parcel,h₁,h₂],hzb⟩

end Coordinates

end
end PhaseTwo.Chart
