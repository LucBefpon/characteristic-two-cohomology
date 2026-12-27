import PhaseTwo.ManuscriptLateFace

/-! # Corollary 11.2, lifting section generators through height

A prescribed section of weight λ is lifted in the full comparison in
degree d(λ) and height h(λ). Strict restriction carries it to a leading
term on the face. The filtered generator lemma then applies.
-/
namespace PhaseTwo.ManuscriptLate.Generators
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Vertex CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {J : Finset F.P} [CommRing B] [Algebra K B]
  {Y : G.AlgebraAction B}

theorem bottom (red : G.Reductive) (r : Rows d J Y) (b : B)
    (hb : b ∈ (d.heightFiltration Y).space 0) : ∃ c : K, b = algebraMap K B c := by
  let W := d.heightFiltration Y
  have hh := (r.height 0 (W.term 0 ⟨b,hb⟩)).mpr ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := faceHeight_connected d J red _ hh
  have he : algebraMap K W.Gr c = W.term 0 ⟨b,hb⟩ :=
    r.equiv.injective ((r.equiv.commutes c).trans hc)
  rw [Algebra.algebraMap_eq_smul_one,← W.term_one,← map_smul,W.term_eq_iff] at he
  have h0 : W.space (0-1) = ⊥ := r.bottom
  rw [h0,Submodule.mem_bot,sub_eq_zero] at he
  exact ⟨c,he.symm.trans (Algebra.algebraMap_eq_smul_one c).symm⟩

variable {s : G.Smooth} {f : Untwist K G.H →ₐ[K] B}

theorem section_lift (v : d.HeightIso (G.cupUntwist s))
    (hv : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist s) (Untwist.sub (G.Hq q)) z)
    (i : face d J) (x : (cartanFaceFamily d J).space i) :
    ∃ (b : Untwist K G.H) (hb : b ∈ d.W (G.cupUntwist s).rep (d.height i.val)),
      b ∈ Untwist.sub (G.Hq (d.degree i.val).toNat) ∧
      v.equiv (d.leading _ _ b hb) = faceIncl d J ((cartanFaceFamily d J).incl i x) := by
  let y := (cartanFaceFamily d J).incl i x
  let z := v.equiv.symm (faceIncl d J y)
  have hz : v.equiv z = faceIncl d J y := v.equiv.apply_symm_apply _
  have hh : z ∈ (d.heightFiltration (G.cupUntwist s)).grade (d.height i.val) := by
    rw [← v.height,hz]
    exact (faceIncl_height d J _ _).mpr (single_part i x _)
  have hg : d.inducedPiece (G.cupUntwist s) (Untwist.sub (G.Hq (d.degree i.val).toNat)) z := by
    rw [← hv,hz,Int.toNat_of_nonneg (show 0 ≤ d.degree i.val from d.degree_nonneg (faceToΛ d J i))]
    exact (faceIncl_degree d J _ _).mpr (single_part i x _)
  obtain ⟨b,hb,hq,he⟩ := hg (d.height i.val)
  obtain ⟨a,ha⟩ := hh
  refine ⟨b,hb,hq,?_⟩
  rw [he,← ha,Increasing.component_term,ha,hz]

theorem filtered (red : G.Reductive)
    (v : d.HeightIso (G.cupUntwist s))
    (hv : ∀ (q : ℕ) z, v.equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.cupUntwist s) (Untwist.sub (G.Hq q)) z)
    (he : PointEquivariant (G.cupUntwist s) Y f)
    (hj : J ⊆ d.roots) (r : Rows d J Y)
    (hr : ∀ (m : ℤ) (x : Untwist K G.H) (hx : x ∈ d.W (G.cupUntwist s).rep m),
      r.equiv (d.leading Y m (f x) (he.map_W hx)) =
        faceProj d J hj (v.equiv (d.leading (G.cupUntwist s) m x hx))) :
    Algebra.adjoin K {b : B | ∃ q ∈ degrees d J,
      b ∈ (Untwist.sub (G.Hq q)).map f.toLinearMap} = ⊤ := by
  let W := d.heightFiltration Y
  refine cor_generators_of_gr_degrees W ?_ (bottom red r)
    (fun q => (Untwist.sub (G.Hq q)).map f.toLinearMap) (degrees d J) ?_
  · intro m hm
    exact eq_bot_iff.mpr (le_trans (d.W_mono Y.rep (show m ≤ -1 by omega)) r.bottom.le)
  let S := Algebra.adjoin K {z : W.Gr | ∃ (m : ℤ) (x : W.space m) (q : ℕ),
    q ∈ degrees d J ∧ x.val ∈ (Untwist.sub (G.Hq q)).map f.toLinearMap ∧ z = W.term m x}
  have hu : ⊤ ≤ S.map r.equiv.toAlgHom := by
    rw [← face_generators red d J]
    apply Algebra.adjoin_le
    rintro _ ⟨i,x,hi,rfl⟩
    obtain ⟨b,hb,hq,hb'⟩ := section_lift v hv i x
    refine ⟨d.leading Y _ (f b) (he.map_W hb),Algebra.subset_adjoin ?_,?_⟩
    · exact ⟨_,⟨f b,he.map_W hb⟩,_,⟨i,hi,
        (Int.toNat_of_nonneg (d.degree_nonneg (faceToΛ d J i))).symm⟩,
        ⟨b,hq,rfl⟩,rfl⟩
    exact (hr _ b hb).trans (by rw [hb',faceProj_faceIncl])
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨w,hw,hwz⟩ := hu (show r.equiv z ∈ ⊤ from trivial)
  exact r.equiv.injective hwz ▸ hw

end
end PhaseTwo.ManuscriptLate.Generators
