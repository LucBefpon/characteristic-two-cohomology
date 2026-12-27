import PhaseTwo.HeightBigradedCartan
import PhaseTwo.HeightBigradedRead

/-! # Exact bigraded image of Levi restriction over every field of characteristic two -/

namespace PhaseTwo.HeightBigraded
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi _root_.PhaseTwo.HeightImage
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightField CohomologyHeight

section
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {V : Increasing K R} {W : Increasing K S} {f : R →ₐ[K] S}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data}
    {A' : Type} [CommRing A'] [Algebra L A'] {H' : AffineGroup L A'}
    {F' : H'.Flag}

def Exact (p : V.Preserves W f) (M : ℕ → Submodule K V.Gr)
    (u : F'.Data) (w : P'.P ≃ₗ[ℤ] F'.P) (c : W.Gr →+* d.Cartan) : Prop :=
  ∀ (q : ℕ) (m : ℤ) (z : W.Gr), z ∈ (M q ⊓ V.grade m).map p.grMap.toLinearMap ↔
    Joint u w q m (c z)

end

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {D : (H.extendField L).Flag} {C : (G.extendField L).Flag}
    {d : D.Data} {u : C.Data} {w : D.P ≃ₗ[ℤ] C.P}



theorem exact_Ext (E : d.HeightIso ((H.extendField L).extUntwist (redH.extendField L).smooth))
    (hc : Characterization (half_preserves (HeightLevi.pullExt redH redG hι)) u w
      (read (CohomologyHeight.H_base redH L) (layers_Ext (redH.extendField L) d) E)) :
    Exact (half_preserves (HeightLevi.pullExt redH redG hι)) (Hdegree redG) u w
      (read (CohomologyHeight.H_base redH L) (layers_Ext (redH.extendField L) d) E) := by
  intro q
  have hb := Hdegree_base redH L q
  unfold Hdegree at hb
  exact criterion (K := K) (L := L) (R := G.FirstExt) (S := H.FirstExt)
    (V := CohomologyHeight.H redG) (W := CohomologyHeight.H redH) (f := ι.pullExt)
    (C := (H.extendField L).FirstExt) (U := CohomologyHeight.H (redH.extendField L))
    (G' := H.extendField L) (P' := D) (d := d) (H' := G.extendField L)
    (F' := C) (u := u) (w := w) (X := (H.extendField L).extUntwist (redH.extendField L).smooth)
    (M := G.FirstExtq q) (N := H.FirstExtq q) (N' := (H.extendField L).FirstExtq q)
    (CohomologyHeight.H_base redH L) (layers_Ext (redH.extendField L) d) E q
    (half_preserves (HeightLevi.pullExt redH redG hι))
    (extractExt redG q) (extractExt redH q)
    (natural_Ext (ι := ι) redH redG q) hb (degree_Ext (redH.extendField L) E q) hc

theorem exact_T (E : d.HeightIso ((H.extendField L).tateUntwist (redH.extendField L).smooth))
    (hc : Characterization (half_preserves (HeightLevi.pullT redH redG hι)) u w
      (read (T_base redH L) (layers_T (redH.extendField L) d) E)) :
    Exact (half_preserves (HeightLevi.pullT redH redG hι)) (Tdegree redG) u w
      (read (T_base redH L) (layers_T (redH.extendField L) d) E) := by
  intro q
  have hb := Tdegree_base redH L q
  unfold Tdegree at hb
  exact criterion (K := K) (L := L) (R := G.T) (S := H.T)
    (V := T redG) (W := T redH) (f := ι.pullT)
    (C := (H.extendField L).T) (U := T (redH.extendField L))
    (G' := H.extendField L) (P' := D) (d := d) (H' := G.extendField L)
    (F' := C) (u := u) (w := w) (X := (H.extendField L).tateUntwist (redH.extendField L).smooth)
    (M := ABReview.tatePiece redG q) (N := ABReview.tatePiece redH q)
    (N' := ABReview.tatePiece (redH.extendField L) q)
    (T_base redH L) (layers_T (redH.extendField L) d) E q
    (half_preserves (HeightLevi.pullT redH redG hι))
    (extractT redG q) (extractT redH q)
    (natural_T (ι := ι) redH redG hι q) hb (degree_T (redH.extendField L) E q) hc

theorem exact_H (E : d.HeightIso ((H.extendField L).cupUntwist (redH.extendField L).smooth))
    (hc : Characterization (half_preserves (HeightLevi.pullH redH redG hι)) u w
      (read (BarH_base redH L) (layers_H (redH.extendField L) d) E)) :
    Exact (half_preserves (HeightLevi.pullH redH redG hι)) (Bdegree redG) u w
      (read (BarH_base redH L) (layers_H (redH.extendField L) d) E) := by
  intro q
  have hb := Bdegree_base redH L q
  unfold Bdegree at hb
  exact criterion (K := K) (L := L) (R := G.H) (S := H.H)
    (V := BarH redG) (W := BarH redH) (f := ι.pullH)
    (C := (H.extendField L).H) (U := BarH (redH.extendField L))
    (G' := H.extendField L) (P' := D) (d := d) (H' := G.extendField L)
    (F' := C) (u := u) (w := w) (X := (H.extendField L).cupUntwist (redH.extendField L).smooth)
    (M := G.Hq q) (N := H.Hq q) (N' := (H.extendField L).Hq q)
    (BarH_base redH L) (layers_H (redH.extendField L) d) E q
    (half_preserves (HeightLevi.pullH redH redG hι))
    (extractH redG q) (extractH redH q)
    (natural_H (ι := ι) redH redG q) hb (degree_H (redH.extendField L) E q) hc

section

local notation "E₀" => AlgebraicClosure K

/-- A single compatible position computes all three bigraded images over K
for every geometric Cartan comparison. No inverse Frobenius on K is used. -/
theorem classify {D : (H.extendField E₀).Flag} (d : D.Data) :
    ∃ (C : (G.extendField E₀).Flag) (u : C.Data) (w : D.P ≃ₗ[ℤ] C.P),
      Standard (ι.scalarExtension E₀) w d u ∧
      (∀ E : d.HeightIso ((H.extendField E₀).extUntwist (redH.extendField E₀).smooth),
        Exact (half_preserves (HeightLevi.pullExt redH redG hι)) (Hdegree redG) u w
          (read (H_base redH E₀) (layers_Ext (redH.extendField E₀) d) E)) ∧
      (∀ E : d.HeightIso ((H.extendField E₀).tateUntwist (redH.extendField E₀).smooth),
        Exact (half_preserves (HeightLevi.pullT redH redG hι)) (Tdegree redG) u w
          (read (T_base redH E₀) (layers_T (redH.extendField E₀) d) E)) ∧
      (∀ E : d.HeightIso ((H.extendField E₀).cupUntwist (redH.extendField E₀).smooth),
        Exact (half_preserves (HeightLevi.pullH redH redG hι)) (Bdegree redG) u w
          (read (BarH_base redH E₀) (layers_H (redH.extendField E₀) d) E)) := by
  obtain ⟨C,u,w,hs,hx,ht,hb⟩ := HeightImage.classify redH redG hι d
  exact ⟨C,u,w,hs,fun E => exact_Ext redH redG hι E (hx E),
    fun E => exact_T redH redG hι E (ht E),fun E => exact_H redH redG hι E (hb E)⟩

end

end
end PhaseTwo.HeightBigraded
