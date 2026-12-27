import PhaseTwo.HeightImageGraded

/-! # Evaluation of a Cartan section sees just its own weight projection -/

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

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}
variable [Infinite K] {d : F.Data} {u : P.Data}
variable {M : Type} [AddCommGroup M] [Module K M] {V : H.Representation M}
    {D : Submodule K M}

/-- An eigenfunctional on any torus-stable subspace sees just one weight. -/
theorem functional (d : F.Data) (a : F.P)
    (hD : ∀ t ∈ d.weights.torus, ∀ x ∈ D, V.onPoints t x ∈ D)
    (l : D →ₗ[K] K)
    (hl : ∀ (x : D) t (ht : t ∈ d.weights.torus),
      l ⟨V.onPoints t x.val,hD t ht _ x.property⟩ = d.weights.χ a t * l x)
    (x : D) :
    l x = l ⟨(d.split V).proj a x.val,(d.split V).proj_mem hD x.property a⟩ := by
  classical
  let W := d.split V
  let y := fun i => (⟨W.proj i x.val,W.proj_mem hD x.property i⟩ : D)
  have hs : ∑ i ∈ W.support x.val, y i = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact W.sum_proj _
  change l x = l (y a)
  rw [← hs,map_sum]
  apply Finset.sum_eq_single
  · intro i _ hi
    obtain ⟨t,ht,hn⟩ := d.weights.separate hi
    have he : (⟨V.onPoints t (y i).val,hD t ht _ (y i).property⟩ : D) =
        d.weights.χ i t • y i := Subtype.ext (W.weight_proj i x.val t ht)
    have h₁ := hl (y i) t ht
    rw [he,map_smul,smul_eq_mul] at h₁
    exact Classical.byContradiction fun hne => hn (mul_right_cancel₀ hne h₁)
  intro ha
  have hz : y a = 0 := Subtype.ext (W.zero_outside ha)
  rw [hz,map_zero]

def coeffAt (E : d.HeightIso Y) (m : ℤ) (i : d.Λ) (g : H.Point K) :
    d.W Y.rep m →ₗ[K] K :=
  (LinearMap.proj g).comp (((d.nabla i.val).subtype).comp
    ((d.cartanFamily.component i).comp
      (E.equiv.toLinearEquiv.toLinearMap.comp ((d.heightFiltration Y).term m))))

theorem coeffAt_apply (E : d.HeightIso Y) (m : ℤ) (i : d.Λ) (g : H.Point K)
    {x : S} (hx : x ∈ d.W Y.rep m) :
    coeffAt E m i g ⟨x,hx⟩ = (E.equiv (d.leading Y m x hx)).val.coeff i g := rfl

theorem coeffAt_translate (E : d.HeightIso Y) (m : ℤ) (i : d.Λ) (g : H.Point K)
    (x : d.W Y.rep m) :
    coeffAt E m i 1 ⟨_,(d.split Y.rep).level_stable m g _ x.property⟩ =
      coeffAt E m i g⁻¹ x := by
  have h₁ : (⟨_,(d.split Y.rep).level_stable m g _ x.property⟩ : d.W Y.rep m) =
      ⟨_,d.W_act Y x.property g⟩ := Subtype.ext (Y.act_rep g x.val)
  rw [h₁,coeffAt_apply,E.action,mul_one]
  rfl

theorem coeffAt_proj (E : d.HeightIso Y) (m : ℤ) (i : d.Λ) (x : d.W Y.rep m) :
    coeffAt E m i 1 x =
      coeffAt E m i 1 ⟨_,(d.split Y.rep).proj_mem
        (fun t _ => (d.split Y.rep).level_stable m t) x.property i.val⟩ := by
  apply functional (V := Y.rep) d i.val _
  intro y t ht
  rw [coeffAt_translate]
  have he := ((E.equiv (d.leading Y m y.val y.property)).property i).2.2 1 t ht
  rw [one_mul] at he
  exact he

theorem coeffAt_ne (E : d.HeightIso Y) (m : ℤ) (i : d.Λ) (g : H.Point K) (x : d.W Y.rep m)
    (hn : coeffAt E m i g x ≠ 0) :
    d.height i.val = m ∧ (d.split Y.rep).proj i.val (Y.rep.onPoints g⁻¹ x.val) ≠ 0 := by
  refine ⟨?_,?_⟩
  · by_contra he
    have hc := (E.height m (d.leading Y m x.val x.property)).mpr ⟨x,rfl⟩ i he
    exact hn (congrFun hc g)
  intro hz
  apply hn
  have he := coeffAt_translate E m i g⁻¹ x
  rw [inv_inv,coeffAt_proj] at he
  rw [← he]
  exact (congrArg _ (Subtype.ext hz : (_ : d.W Y.rep m) = 0)).trans (map_zero _)


end
end PhaseTwo.HeightImage
