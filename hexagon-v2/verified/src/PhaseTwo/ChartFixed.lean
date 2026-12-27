import PhaseTwo.ChartAmbient
import PhaseTwo.BranchDiagonal

/-!
# The fixed locus on the ambient chart

Over a principal open, inversion on the target is transported by
exchanging the outer variables and applying twisted inversion in the
middle. On geometric points the middle condition is the involution
equation in the central quotient.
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

variable {ι : Type}
open MvPolynomial
variable (u : Motion G ι) (j : N.Hom G) (n : G.Point K)

variable {θ : N.Hom N} {r : ℕ} {T : N.Torus r} {H : Subgroup (N.Point K)}

def flipChart (θ : N.Hom N) (ι : Type) :
    MvPolynomial (ι ⊕ ι) B →ₐ[K] MvPolynomial (ι ⊕ ι) B :=
  parcel ((θ.point (⟨constants K _ B⟩ : N.Point (MvPolynomial (ι ⊕ ι) B)))⁻¹)
    (fun i => X (Sum.inr i)) (fun i => X (Sum.inl i))

theorem flipChart_at (b : N.Point R) (x y : ι → R) :
    (parcel b x y).comp (flipChart θ ι) = parcel ((θ.point b)⁻¹) y x := by
  rw [flipChart,comp_parcel,map_inv]
  have he : Point.extend (parcel b x y)
      (⟨constants K (ι ⊕ ι) B⟩ : N.Point (MvPolynomial (ι ⊕ ι) B)) = b :=
    Point.ext (poly_constants _ _)
  have hx : parcel b x y ∘ (fun i => X (Sum.inl i)) = x := funext fun i => poly_X _ _ _
  have hy : parcel b x y ∘ (fun i => X (Sum.inr i)) = y := funext fun i => poly_X _ _ _
  rw [hx,hy,show ∀ b, Point.extend (G := N) (parcel _ x y) (θ.point b) =
    θ.point (Point.extend (parcel _ x y) b) from fun _ => rfl,he]

theorem inverted (hi : n⁻¹ = n) (hθ : j.comp θ = (conjugate n).comp j)
    (b : N.Point K) (x y : ι → K) :
    chartPoint u j n ((θ.point b)⁻¹) y x = (chartPoint u j n b x y)⁻¹ := by
  have he : j.point (θ.point b) = n⁻¹ * j.point b * n := by
    have h := congrArg (fun f : N.Hom G => f.point b) hθ
    exact h.trans (conjugate_point n (j.point b))
  rw [hi] at he
  rw [chartPoint,chartPoint,map_inv,he,show base K n = n from rfl]
  group

theorem invol_iff (g : G.Point R) : g^2 = 1 ↔ g⁻¹ = g := by
  rw [pow_two]
  exact ⟨inv_eq_of_mul_eq_one_right,fun h => by simpa only [h] using inv_mul_cancel g⟩

variable [CharP K 2] [IsAlgClosed K]

theorem middle (h : Factors H T θ) (s : N.separating) (b : N.Point K) :
    (θ.point b)⁻¹ = b ↔ ((projection s h.central).point b)^2 = 1 := by
  let q := projection s h.central
  obtain ⟨m,hm,t,ht,rfl⟩ := h.product b
  have hq : q.point t = 1 := (fibre s h.central _).mpr (by rwa [T.splitMap_ground])
  have e : (q.point m)⁻¹ = q.point m ↔ m⁻¹ = m := by
    have he : (h.map s).point (Hull.member H hm) = q.point m := by
      change q.point ((Hull.incl H).point (Hull.member H hm)) = _
      rw [Hull.incl_member]
    rw [← he,← map_inv,(h.bijective s).injective.eq_iff,
      ← (Hull.point_inj H).eq_iff,map_inv,Hull.incl_member]
  change (θ.point (m*t))⁻¹ = m*t ↔ (q.point (m*t))^2 = 1
  rw [map_mul,h.fixed m hm,h.inverse t ht,mul_inv_rev,inv_inv,
    ← Subgroup.mem_center_iff.mp (h.central ht) m⁻¹,mul_left_inj,map_mul,hq,mul_one,invol_iff,e]

theorem fixed_diagonal (hi : n⁻¹ = n) (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (s : N.separating) (b : N.Point K) (x : ι → K)
    (hb : ((projection s h.central).point b)^2 = 1) :
    (chartPoint u j n b x x)^2 = 1 := by
  rw [invol_iff,← inverted u j n hi hθ,(middle h s b).mpr hb]

theorem fixed_near [Finite ι] [Algebra.FiniteType K B]
    (hi : n⁻¹ = n) (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (s : N.separating)
    (hf : JetAt (ambient u j n) (center N ι)) :
    ∃ t : MvPolynomial (ι ⊕ ι) B, center N ι t ≠ 0 ∧
      ∀ (b : N.Point K) (x y : ι → K), parcel b x y t ≠ 0 →
        ((chartPoint u j n b x y)^2 = 1 ↔
          x = y ∧ ((projection s h.central).point b)^2 = 1) := by
  let := poly_type K (ι ⊕ ι) B
  obtain ⟨t,ht,he⟩ := Branch.diagonal hf (flipChart θ ι)
    (by rw [center,flipChart_at,map_one,inv_one])
  refine ⟨t,ht,fun b x y hb => ⟨fun h' => ?_,?_⟩⟩
  · have ee := he (parcel b x y) hb (by
      rw [flipChart_at,ambient_at,ambient_at,inverted u j n hi hθ,(invol_iff _).mp h'])
    rw [flipChart_at,parcel_eq] at ee
    exact ⟨ee.2.2,(middle h s b).mp ee.1⟩
  · rintro ⟨rfl,h'⟩
    exact fixed_diagonal u j n hi hθ h s b x h'

end
end PhaseTwo.Chart
