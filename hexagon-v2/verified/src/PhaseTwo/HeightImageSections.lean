import PhaseTwo.HeightImagePosition

/-! # Surjectivity of restriction on the retained sections -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


variable {d : F.Data} {u : P.Data}

theorem eval_induced [Infinite K] (d : F.Data) {a : F.P} {x : A} (hx : x ∈ d.inducedSpace a) :
    H.regular x 1 = H.regular ((d.split H.leftRegular.rep).proj a x) 1 := by
  let D := d.inducedSpace a
  have hs : ∀ t ∈ d.weights.torus, ∀ y ∈ D, H.leftRegular.rep.onPoints t y ∈ D := by
    rw [H.leftRegular_points]
    exact fun t _ => d.inducedSpace_stable _ t
  let l : D →ₗ[K] K := (LinearMap.proj (1 : H.Point K)).comp (H.regular.toLinearMap.domRestrict D)
  apply functional (V := H.leftRegular.rep) d a hs l _ ⟨x,hx⟩
  intro y t ht
  change H.regular (H.leftRegular.rep.onPoints t y.val) 1 =
    d.weights.χ a t * H.regular y.val 1
  rw [H.leftRegular_points,H.regular_left,mul_one]
  have h := (d.mem_inducedSpace.mp y.property).2.2 1 t ht
  rwa [one_mul] at h

theorem eval_leading [Infinite K] (h : Matches ι e) {a : F.P} {b : P.P} (he : e a = b)
    {r : A} {x v : B} (hx : x ∈ u.inducedSpace b) (hv : G.regular v 1 = 1)
    (hl : LeviCheck.Leading d (G.leftRegular.alongHom ι).rep a v r x) (g : H.Point K) :
    G.regular x (ι.point g) = H.regular r g := by
  let V := (G.leftRegular.alongHom ι).rep
  let z := V.onPoints g⁻¹ x
  have hm : z ∈ u.inducedSpace b := LeviCheck.stable_induced ι u b g⁻¹ x hx
  have hz : (u.split G.leftRegular.rep).proj b z = g.eval r • v := by
    have ht := projection (f := LinearMap.id) (LeviCheck.along_points G.leftRegular ι) h d u a z
    rw [he] at ht
    change (d.split V).proj a z = (u.split G.leftRegular.rep).proj b z at ht
    rw [← ht]
    have hp := hl.eq g⁻¹ (i := a) le_rfl
    rw [inv_inv,(d.split V).proj_same hl.weight] at hp
    exact hp
  have h₀ : G.regular z 1 = G.regular x (ι.point g) := by
    change G.regular ((G.leftRegular.alongHom ι).rep.onPoints g⁻¹ x) 1 = _
    rw [LeviCheck.along_left,G.regular_left,map_inv,inv_inv,mul_one]
  rw [← h₀,eval_induced u hm,hz,map_smul,Pi.smul_apply,hv,smul_eq_mul,mul_one,H.regular_apply]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- Restriction on sections is onto, without any condition on the
inseparability of the derived subgroup's center. -/
theorem Standard.sections (h : Standard ι e d u) (redH : H.Reductive) (redG : G.Reductive)
    {a : F.P} {j : u.Λ} (he : e a = j.val) (f : d.nabla a) :
    ∃ z : u.nabla j.val, ∀ g : H.Point K, z.val (ι.point g) = f.val g := by
  let p := u.orderSectionData redG
  let v := p.topSection j
  have hh : d.weights.Highest (G.leftRegular.alongHom ι).rep.onPoints a v := by
    constructor
    · apply HeightLevi.weight (f := LinearMap.id) (LeviCheck.along_points G.leftRegular ι) h.torus d u
      rw [he]
      change v ∈ u.weights.eig G.leftRegular.rep.onPoints j.val
      rw [G.leftRegular_points]
      exact (p.topSection_high j).1
    intro g hg
    rw [LeviCheck.along_left]
    exact (p.topSection_high j).2 _ (h.upper redH redG hg)
  obtain ⟨r,hr⟩ := f.property.1
  change H.regular r = f.val at hr
  have hmem : r ∈ d.inducedSpace a := d.mem_inducedSpace.mpr (hr.symm ▸ f.property)
  obtain ⟨x,hx,hl⟩ := LeviCheck.full_induced redH redG ι d u h.place j.val a v
    (p.topSection_mem j) (p.topSection_ne j) hh r hmem
  exact ⟨⟨G.regular x,u.mem_inducedSpace.mp hx⟩,fun g =>
    (eval_leading h.torus he hx (p.topSection_one j) hl g).trans (congrFun hr g)⟩


end
end PhaseTwo.HeightImage
