import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.NatCard

/-- The entries of a dense adjacency matrix for a finite simple graph. -/
structure KMVQ50.DenseGraph (n : ℕ) where
  adj : Matrix (Fin n) (Fin n) Bool
  symm : ∀ i j, adj i j = adj j i
  diag : ∀ i, adj i i = false

/-- Count the edges by scanning all ordered pairs and retaining the upper triangle. -/
def KMVQ50.edgeCount {n : ℕ} (G : KMVQ50.DenseGraph n) : ℕ :=
  ((List.finRange n ×ˢ List.finRange n).filterMap fun p =>
    if h : p.1 < p.2 ∧ G.adj p.1 p.2 = true then
      some (⟨p, h⟩ : { p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 = true })
    else none).length

def KMVQ50.graphIso {n m : ℕ} (G : KMVQ50.DenseGraph n) (H : KMVQ50.DenseGraph m) : Prop :=
  ∃ f : Fin n ≃ Fin m, ∀ i j, G.adj i j = H.adj (f i) (f j)

/-- Column i of C gives the coordinates of the square of natural basis vector i. -/
def KMVQ50.algebraIso {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (C : Matrix I I K) (D : Matrix J J K) : Prop :=
  ∃ f : (I → K) ≃ₗ[K] (J → K), ∀ x y, f (C.toLin' (x * y)) = D.toLin' (f x * f y)

/-- Vertex coordinates are followed by one coordinate for each edge. -/
abbrev KMVQ50.IncidenceIndices {n : ℕ} (G : KMVQ50.DenseGraph n) :=
  Fin n ⊕ Fin (KMVQ50.edgeCount G)

/-- Correctness and work counts for both reductions in the fixed-field part of Question 50.
The forward count is the number of core candidates plus the number of output cells.
The reverse count is the number of endpoint pairs scanned plus the number of output cells. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Finite K],
    let u := Nat.card Kˣ
    (∃ encode : ∀ n, Matrix (Fin n) (Fin n) K → Σ N : ℕ, KMVQ50.DenseGraph N,
      (∀ {n m} (C : Matrix (Fin n) (Fin n) K) (D : Matrix (Fin m) (Fin m) K),
        IsUnit C → IsUnit D →
          (KMVQ50.algebraIso C D ↔ KMVQ50.graphIso (encode n C).2 (encode m D).2)) ∧
      (∀ n (C : Matrix (Fin n) (Fin n) K),
        (encode n C).1 ≤ 35 * u * (n * n + 1) ∧
        n * u + 4 * (n * u) * (n * u) + (encode n C).1 ^ 2 ≤
          (u + 4 * u ^ 2) * (n * n + 1) + (35 * u * (n * n + 1)) ^ 2)) ∧
    (∃ encode : ∀ {n} (G : KMVQ50.DenseGraph n),
        Matrix (KMVQ50.IncidenceIndices G) (KMVQ50.IncidenceIndices G) K,
      (∀ {n} (G : KMVQ50.DenseGraph n), IsUnit (encode G) ∧
        n * n + (n + KMVQ50.edgeCount G) ^ 2 ≤ n * n + (n + n * n) ^ 2) ∧
      (∀ {n m} (G : KMVQ50.DenseGraph n) (H : KMVQ50.DenseGraph m),
        KMVQ50.graphIso G H ↔ KMVQ50.algebraIso (encode G) (encode H)))
