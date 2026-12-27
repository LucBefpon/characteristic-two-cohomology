import PhaseTwo.ManuscriptLateBlocksProduct

/-! # Theorem 12.6, multiplication as a homomorphism of affine groups -/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G}
attribute [local instance] tensor_finiteType
variable {R : Type} [CommRing R] [Algebra K R]

def Commutes (ι : L.Hom G) (κ : M.Hom G) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (x : L.Point R) (y : M.Point R),
    Commute (ι.point x) (κ.point y)

abbrev left (ι : L.Hom G) (M : AffineGroup K C) := ι.comp (fstHom L M)
abbrev right (L : AffineGroup K B) (κ : M.Hom G) := κ.comp (sndHom L M)

theorem commutes [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    [CharP K 2] [IsAlgClosed K] (h : L.Reductive) (k : M.Reductive)
    (h₀ : ∀ (x : L.Point K) (y : M.Point K), Commute (ι.point x) (κ.point y)) :
    Commutes ι κ := by
  let H := prodGroup L M
  let u := left ι M
  let v := right L κ
  have he : u.point H.generic * v.point H.generic = v.point H.generic * u.point H.generic := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply H.separating_of_smooth (reductive h k).smooth
    intro z
    rw [← Point.extend_eval,← Point.extend_eval,map_mul,map_mul,u.point_extend,v.point_extend]
    exact congrArg (fun w : G.Point K => w.eval a)
      (h₀ ((fstHom L M).point z) ((sndHom L M).point z)).eq
  intro S _ _ x y
  obtain ⟨z,hz,hz'⟩ := pair x y
  have hp := congrArg (Point.extend z.eval) he
  rw [map_mul,map_mul,u.point_extend,v.point_extend] at hp
  rw [← hz,← hz']
  exact hp

def times (ι : L.Hom G) (κ : M.Hom G) : A →ₐ[K] B ⊗[K] C :=
  ((left ι M).point (prodGroup L M).generic * (right L κ).point (prodGroup L M).generic).eval

theorem times_eval (z : (prodGroup L M).Point R) :
    (⟨z.eval.comp (times ι κ)⟩ : G.Point R) =
      ι.point ((fstHom L M).point z) * κ.point ((sndHom L M).point z) := by
  change Point.extend z.eval ((left ι M).point (prodGroup L M).generic *
    (right L κ).point (prodGroup L M).generic) = _
  rw [map_mul,Hom.point_extend,Hom.point_extend]
  rfl

def mult (h : Commutes ι κ) : (prodGroup L M).Hom G where
  pull := times ι κ
  product x y := by
    rw [times_eval,times_eval,times_eval,map_mul,map_mul,map_mul,map_mul,mul_assoc,
      ← mul_assoc (ι.point ((fstHom L M).point y)),(h _ _).eq]
    simp only [mul_assoc]

theorem mult_point (h : Commutes ι κ) (x : (prodGroup L M).Point R) :
    (mult h).point x = ι.point ((fstHom L M).point x) * κ.point ((sndHom L M).point x) :=
  times_eval x

theorem mult_surjective (h : Commutes ι κ)
    (hg : (ι.point (R := K)).range ⊔ (κ.point (R := K)).range = ⊤) :
    Function.Surjective ((mult h).point (R := K)) := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← hg]
  refine sup_le ?_ ?_
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz,hz'⟩ := pair x (1 : M.Point K)
    exact ⟨z,by rw [mult_point,hz,hz',map_one,mul_one]⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz,hz'⟩ := pair (1 : L.Point K) y
  exact ⟨z,by rw [mult_point,hz,hz',map_one,one_mul]⟩

theorem mult_central (h : Commutes ι κ) (hi : ι.ClosedImmersion) (hj : κ.ClosedImmersion) :
    Central (mult h) := by
  intro S _ _ z hz
  rw [mult_point] at hz
  apply Subgroup.mem_center_iff.mpr
  intro w
  apply Product.point_ext
  · apply hi.injective
    rw [map_mul,map_mul,map_mul,map_mul,mul_eq_one_iff_eq_inv.mp hz]
    exact (h _ _).inv_right.eq
  apply hj.injective
  rw [map_mul,map_mul,map_mul,map_mul,(inv_eq_of_mul_eq_one_right hz).symm]
  exact (h _ _).symm.inv_right.eq

theorem factor_iso [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    [CharP K 2] [IsAlgClosed K] (hs : Semisimple G) (hc : SimplyConnected G)
    (h : Semisimple L) (k : Semisimple M) (hi : ι.ClosedImmersion) (hj : κ.ClosedImmersion)
    (ho : ∀ (x : L.Point K) (y : M.Point K), Commute (ι.point x) (κ.point y))
    (hg : (ι.point (R := K)).range ⊔ (κ.point (R := K)).range = ⊤) :
    ∃ e : (prodGroup L M).Isomorphism G, ∀ {S : Type} [CommRing S] [Algebra K S]
      (x : (prodGroup L M).Point S), e.hom.point x =
        ι.point ((fstHom L M).point x) * κ.point ((sndHom L M).point x) := by
  have hp : Commutes ι κ := commutes (ι := ι) (κ := κ) h.reductive k.reductive ho
  obtain ⟨e,he⟩ := split hs.reductive hc (semisimple h k) (mult_surjective hp hg)
    (mult_central hp hi hj)
  exact ⟨e,fun x => by rw [he,mult_point]⟩

end
end PhaseTwo.ManuscriptLate.Blocks
