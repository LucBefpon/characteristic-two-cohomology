import PhaseTwo.ManuscriptEmbeddingLiftKernel

/-!
# An upper-invariant power from a regular family

Translate both flag variables, then take a determinant divided by
the nonzero determinant of the diagonal. The result is fixed by
every simultaneous covariance of the family.
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


variable {l : ℕ} {f : G.Point K → R} {Z : G.Point K → G.Point K → R}
    {z : S} {e : ℕ}

omit [Algebra.FiniteType K A] in
theorem Extension.det_image (h : Extension q (index e • ρ) (onCell q f) Z)
    (b : Pairing q ρ r s) (p : R →ₐ[K] S) (hp : ∀ g, p (f g) = z)
    (L : Nodes d (index e • ρ) l) :
    p (table Z L.u).det = z^l * algebraMap K S (table (diagonal q r (index e)) L.u).det := by
  have ht : p.toRingHom.mapMatrix (table Z L.u) =
      z • (algebraMap K S).mapMatrix (table (diagonal q r (index e)) L.u) := by
    ext i j
    change p (Z (L.u i) (L.u j)) =
      z * algebraMap K S (diagonal q r (index e) (L.u i) (L.u j))
    exact (h.constant b p.toLinearMap hp _ _).trans ((Algebra.smul_def _ _).trans (mul_comm _ _))
  change p.toRingHom _ = _
  rw [RingHom.map_det,ht,Matrix.det_smul,Fintype.card_fin,RingHom.map_det]

theorem Pairing.power (b : Pairing q ρ r s) (red : G.Reductive) (h : q.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hf : Regular f) (p : R →ₐ[K] S) (hp : ∀ g, p (f g) = z) :
    ∃ (l : ℕ), 0 < l ∧ ∃ x : R, p x = z^l ∧
      ∀ t : G.Point K, ∀ φ : R →ₐ[K] R, (∀ g, f (t*g) = φ (f g)) → φ x = x := by
  obtain ⟨u,hu,ha⟩ := average q.separates d hf
  obtain ⟨e,he⟩ := b.cells red h hc hd hu
  have hl : e ≤ index e := by have := Nat.lt_two_pow_self (n := e); unfold index; omega
  obtain ⟨Z,hz⟩ := he _ hl
  obtain ⟨l,⟨L⟩⟩ := nodes q (index e • ρ)
  let c := (table (diagonal q r (index e)) L.u).det
  have hn : c ≠ 0 := b.diagonal_det red h hc e L
  refine ⟨l,b.positive _ L,c⁻¹ • (table Z L.u).det,?_,?_⟩
  · rw [map_smul,hz.det_image b p (ha.constant p.toLinearMap hp),Algebra.smul_def,
      mul_left_comm,←map_mul,inv_mul_cancel₀ hn,map_one,mul_one]
  intro t φ ht
  have hu' := ha.translate hf t φ.toLinearMap ht
  have htable : φ.toRingHom.mapMatrix (table Z L.u) = table Z (fun i => t*L.u i) := by
    ext i j
    exact (hz.translate t φ.toLinearMap hu' (L.u i) (L.u j)).symm
  rw [map_smul]
  apply congrArg (c⁻¹ • ·)
  change φ.toRingHom _ = _
  rw [RingHom.map_det,htable,L.change t (hz.left (b.fixed _) h (ha.torus hf)) hz.right,
    b.change_one red h hc e L,one_smul]

end
end PhaseTwo.ManuscriptEmbedding.Lift
