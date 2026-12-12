import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
    let graphMul : (V → ℝ) → (V → ℝ) → (V → ℝ) :=
      fun x y j => Finset.univ.sum fun i => G.adjMatrix ℝ i j * (x i * y i)
    let walkMul : (V → ℝ) → (V → ℝ) → (V → ℝ) :=
      fun x y j => Finset.univ.sum fun i =>
        (G.adjMatrix ℝ i j / (G.degree i : ℝ)) * (x i * y i)
    let isomorphic : Prop :=
      ∃ e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ),
        ∀ x y, e (graphMul x y) = walkMul (e x) (e y)
    ¬ isomorphic →
      (∀ f : (V → ℝ) →ₗ[ℝ] (V → ℝ),
        (∀ x y, f (graphMul x y) = walkMul (f x) (f y)) → f = 0) ∧
      (∀ f : (V → ℝ) →ₗ[ℝ] (V → ℝ),
        (∀ x y, f (walkMul x y) = graphMul (f x) (f y)) → f = 0)
