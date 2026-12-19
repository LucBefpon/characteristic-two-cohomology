import CharTwo.SymbolPairLattices

/-!
# Functorial identification for arbitrary choices of positive pairs

There is a unique transport on characters for each isomorphism, allowing
an arbitrary inner adjustment to match the pairs. For three presentations
the two successive transports equal the direct transport, even if the
intermediate chart and Borel are unrelated to the other two choices.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable {C : Type} [CommRing C] [Algebra K C] {L : AffineGroup K C}

def identity (G : AffineGroup K A) : G.Isomorphism G :=
  ⟨Hom.id G,Hom.id G,rfl,rfl⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] (red : H.Reductive)
    (F : G.Flag) (J : H.Flag)

/-- A transporter is used only to realize the comparison on modules. -/
def transporter : H.Point K := (i.adjust red F J).choose

def adjusted : G.Isomorphism H := i.thenIso (inner (i.transporter red F J))

def matching : (i.adjusted red F J).Alignment F J :=
  Classical.choice (i.adjust red F J).choose_spec

def pullWeights : J.P ≃ₗ[ℤ] F.P := (i.matching red F J).e

theorem adjusted_point (x : G.Point K) :
    (i.adjusted red F J).hom.point x =
      (i.transporter red F J)⁻¹*i.hom.point x*i.transporter red F J :=
  conjugate_at (i.transporter red F J) (i.hom.point x)

theorem pullWeights_eq {g : H.Point K} (c : (i.thenIso (inner g)).Alignment F J) :
    i.pullWeights red F J = c.e :=
  Alignment.adjust_unique red (i.matching red F J) c

theorem pullWeights_direct (c : i.Alignment F J) : i.pullWeights red F J = c.e :=
  (c.congr_inner red (i.matching red F J) _ (i.adjusted_point red F J)).symm

theorem pullWeights_character (a : J.P) (v : TorusPoints K F.rank) :
    character (i.pullWeights red F J a) v =
      character a (pullPoints K (i.pullWeights red F J).toLinearMap v) :=
  (character_pull _ _ _).symm

theorem pullWeights_unique (e : J.P ≃ₗ[ℤ] F.P) {g : H.Point K}
    (hp : ∀ x, x ∈ F.plus ↔ g⁻¹*i.hom.point x*g ∈ J.plus)
    (ht : ∀ u, g⁻¹*i.hom.point (F.T.τ u)*g = J.T.τ (pullPoints K e.toLinearMap u)) :
    i.pullWeights red F J = e := by
  let j := i.thenIso (inner g)
  have hj (x : G.Point K) : j.hom.point x = g⁻¹*i.hom.point x*g := conjugate_at g (i.hom.point x)
  have h : j.Preserves F J := by
    refine ⟨fun x => ?_,fun x => by rw [hj,hp]⟩
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,(ht u).symm.trans (hj _).symm⟩
    rintro ⟨v,hv⟩
    let u := pullPoints K e.symm.toLinearMap v
    have he : pullPoints K e.toLinearMap u = v := by
      funext k
      change character (e (unitVector k)) (pullPoints K e.symm.toLinearMap v) = _
      rw [character_pull,LinearEquiv.coe_coe,e.symm_apply_apply,character_unit]
    refine ⟨u,(j.points K).injective ?_⟩
    change j.hom.point _ = j.hom.point _
    rw [hj,ht,he,hv]
  obtain ⟨c⟩ := h.align red
  rw [i.pullWeights_eq red F J c]
  have he : c.e.toLinearMap = e.toLinearMap := map_unique (K := K) fun u =>
    J.T.injective ((c.pull u).symm.trans ((hj _).trans (ht u)))
  exact LinearEquiv.ext fun a => DFunLike.congr_fun he a

theorem pullWeights_id (J : H.Flag) :
    (identity H).pullWeights red J J = LinearEquiv.refl ℤ J.P := by
  apply pullWeights_unique _ _ _ _ _ (g := 1)
  · intro x
    change _ ↔ (1 : H.Point K)⁻¹*x*1 ∈ _
    rw [inv_one,one_mul,mul_one]
  intro u
  change (1 : H.Point K)⁻¹*J.T.τ u*1 = _
  rw [inv_one,one_mul,mul_one]
  exact congrArg J.T.τ (funext fun k => (character_unit u k).symm)

variable [Algebra.FiniteType K C] (j : H.Isomorphism L) (t : L.Reductive) (D : L.Flag)

theorem pullWeights_comp (k : G.Isomorphism L)
    (hk : ∀ x : G.Point K, k.hom.point x = j.hom.point (i.hom.point x)) :
    k.pullWeights t F D = (j.pullWeights t J D).trans (i.pullWeights red F J) := by
  let p := i.matching red F J
  let q := j.matching t J D
  let z := j.hom.point (i.transporter red F J)*j.transporter t J D
  have he (x : G.Point K) : z⁻¹*k.hom.point x*z =
      (j.adjusted t J D).hom.point ((i.adjusted red F J).hom.point x) := by
    rw [hk,j.adjusted_point,i.adjusted_point,map_mul,map_mul,map_inv]
    simp only [z,mul_inv_rev,mul_assoc]
  apply k.pullWeights_unique _ _ _ _ (g := z)
  · intro x
    rw [he,q.positive,p.positive]
  intro u
  rw [he,p.pull,q.pull]
  apply congrArg D.T.τ
  funext a
  exact character_pull p.e.toLinearMap u (q.e (unitVector a))

theorem pullWeights_then :
    (i.thenIso j).pullWeights t F D = (j.pullWeights t J D).trans (i.pullWeights red F J) :=
  i.pullWeights_comp red F J j t D _ (fun _ => rfl)

end
end CharTwo.AffineGroup.Isomorphism
