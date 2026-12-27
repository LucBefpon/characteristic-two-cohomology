import PhaseTwo.ManuscriptAtlasClosed

/-!
# Returning points and the pullback homomorphism of local rings
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

variable {σ : E →ₐ[K] E} {Q : Ideal T}

def Sends (σ : E →ₐ[K] E) (P Q : Ideal T) : Prop :=
  ∀ t : T, Vanish P (σ t) ↔ t ∈ Q

theorem Defined.image (hd : Defined σ P) (hs : Stalk P L I) :
    ∃ Q : Ideal T, Q.IsPrime ∧ Sends σ P Q := by
  let f := (σ.comp T.val).codRestrict L fun t => (germ_iff hs).mp (hd t)
  have hi : I.IsPrime := by
    obtain ⟨_,_,_,_,_,rfl⟩ := hs
    infer_instance
  refine ⟨I.comap f.toRingHom,hi.comap _,fun t => ?_⟩
  rw [vanish_iff hs]
  exact ⟨fun h => h.choose_spec,fun h => ⟨(f t).property,h⟩⟩

theorem germ_quotient (hs : Stalk P L I) {x y z : E} (hx : Germ P x)
    (hy : Germ P y) (hn : ¬ Vanish P y) (he : z*y = x) : Germ P z := by
  let b : L := ⟨y,(germ_iff hs).mp hy⟩
  obtain ⟨v,hv⟩ := (hs.unit b (fun h => hn ((vanish_iff hs).mpr ⟨b.property,h⟩))).exists_right_inv
  have eq : x*(v : E) = z := by
    rw [←he,mul_assoc,show y*(v : E) = 1 from congrArg Subtype.val hv,mul_one]
  exact (germ_iff hs).mpr (eq ▸ L.mul_mem ((germ_iff hs).mp hx) v.property)

theorem vanish_base (hs : Stalk P L I) (s : T) : Vanish P (s : E) ↔ s ∈ P := by
  rw [vanish_iff hs]
  obtain ⟨hu,hu'⟩ := hs.base s
  exact ⟨fun h => hu'.mp h.choose_spec,fun h => ⟨hu,hu'.mpr h⟩⟩

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {g : G.Point K}

theorem Sends.reverse (h : Sends (translate X E g) P Q) (hs : Stalk P L I)
    {s : T} (hn : s ∉ P) : ¬ Vanish Q (translate X E g⁻¹ s) := by
  rintro ⟨b,a,hb,he,ha⟩
  have e := congrArg (translate X E g) he
  rw [map_mul,←ChartModel.translate_mul,mul_inv_cancel,ChartModel.translate_one] at e
  have hv := (vanish_iff hs).mp ((h a).mpr ha)
  obtain ⟨v,hu⟩ := (hs.unit ⟨_,(hs.base s).choose⟩
    (mt (hs.base s).choose_spec.mp hn)).exists_right_inv
  have eq : (v : E) * translate X E g a = translate X E g b := by
    rw [←e,←mul_assoc,mul_comm _ (s : E),show (s : E)*(v : E) = 1 from
      congrArg Subtype.val hu,one_mul]
  apply hb
  apply (h b).mp
  rw [vanish_iff hs,←eq]
  exact ⟨_,I.mul_mem_left v hv.choose_spec⟩

theorem Sends.germs [IsFractionRing T E] (h : Sends (translate X E g) P Q)
    (hs : Stalk P L I) (hq : Q.IsPrime) (hd : Defined (translate X E g⁻¹) Q)
    (x : E) (hx : Germ P x) : Germ Q (translate X E g⁻¹ x) := by
  obtain ⟨L',I',hs'⟩ := stalk_exists hq
  obtain ⟨b,a,hb,he⟩ := hx
  exact germ_quotient hs' (hd a) (hd b) (h.reverse hs hb) (by rw [←map_mul,he])

end
end PhaseTwo.ManuscriptEmbedding.Atlas
