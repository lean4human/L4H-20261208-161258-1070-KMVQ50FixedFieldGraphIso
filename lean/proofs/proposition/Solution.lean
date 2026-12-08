-- trureturing-ref: 6c7958c1a9364a81a5d84f1ec67bd3484a2915ea
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism

open D5.S3.QuadraticForms.EvolutionAlgebras.FiniteFieldGraphIsomorphism

private def asSimpleGraph {n : ℕ} (G : KMVQ50.DenseGraph n) : SimpleGraph (Fin n) where
  Adj i j := G.adj i j = true
  symm := ⟨fun {i j} h => (G.symm j i).trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((G.diag i).symm.trans h)⟩

private instance {n : ℕ} (G : KMVQ50.DenseGraph n) : DecidableRel (asSimpleGraph G).Adj :=
  fun i j => inferInstanceAs (Decidable (G.adj i j = true))

private theorem denseGraphIso_iff {n m : ℕ} (G : KMVQ50.DenseGraph n) (H : KMVQ50.DenseGraph m) :
    KMVQ50.graphIso G H ↔ Nonempty (asSimpleGraph G ≃g asSimpleGraph H) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
    intro i j
    change H.adj (f i) (f j) = true ↔ G.adj i j = true
    rw [hf]
  · rintro ⟨f⟩
    exact ⟨f.toEquiv, fun i j => Bool.eq_iff_iff.mpr f.map_rel_iff.symm⟩

private def graphOutput {K : Type} [Field K] [DecidableEq K] {n u : ℕ}
    (g : Kˣ) (C : Matrix (Fin n) (Fin n) K) (e : Fin (n * u) ≃ Fin n × Kˣ) :
    KMVQ50.DenseGraph (graphVertices (relations g C) e).length where
  adj := graphAdjacency (relations g C) e
  symm i j := by
    obtain ⟨f, hf⟩ := graphAdjacency_correct (relations g C) e
    have hsymm := (simpleGraph (relations g C)).adj_comm (f i) (f j)
    exact Bool.eq_iff_iff.mpr ((hf i j).trans (hsymm.trans (hf j i).symm))
  diag i := by
    obtain ⟨f, hf⟩ := graphAdjacency_correct (relations g C) e
    exact Bool.eq_false_iff.mpr fun h => ((hf i i).mp h).ne rfl

private def incidenceOutput {K : Type} [Field K] {n : ℕ} (G : KMVQ50.DenseGraph n) :
    Matrix (KMVQ50.IncidenceIndices G) (KMVQ50.IncidenceIndices G) K :=
  incidenceArray (asSimpleGraph G)

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ _
  classical
  let : Fintype K := Fintype.ofFinite K
  let u := Nat.card Kˣ
  let units : Fin u ≃ Kˣ := (finCongr (Nat.card_eq_fintype_card (α := Kˣ))).trans
    (Fintype.equivFin Kˣ).symm
  let points (n : ℕ) : Fin (n * u) ≃ Fin n × Kˣ :=
    finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr units)
  obtain ⟨g, hg, _⟩ := matrix_isomorphic_iff_graph (K := K)
  refine ⟨⟨fun n C => ⟨_, graphOutput g C (points n)⟩, ?_, ?_⟩,
    ⟨fun G => incidenceOutput G, ?_, ?_⟩⟩
  · intro n m C D _ hD
    exact dense_graph_reduction hg C D hD (points n) (points m)
  · intro n C
    have hsize : (graphVertices (relations g C) (points n)).length ≤ 35 * u * (n * n + 1) := by
      obtain ⟨f, _⟩ := graphAdjacency_correct (relations g C) (points n)
      simpa only [← Nat.card_congr f, Nat.card_fin] using graph_vertex_bound g C
    refine ⟨hsize, ?_⟩
    have hcount : (coreCandidates (points n)).length = n * u + 4 * (n * u) * (n * u) := by
      simp [coreCandidates, List.length_product]
      ring
    have hwork := forwardWork_bound g C (points n)
    rw [forwardWork, hcount] at hwork
    exact hwork
  · intro n G
    obtain ⟨hG, _, _, hwork, _⟩ := dense_incidence_reduction (K := K) (asSimpleGraph G) (asSimpleGraph G)
    exact ⟨hG, hwork⟩
  · intro n m G H
    obtain ⟨_, _, h, _, _⟩ := dense_incidence_reduction (K := K) (asSimpleGraph G) (asSimpleGraph H)
    exact (denseGraphIso_iff G H).trans h.symm
