import Target

open scoped BigOperators

private def graphProduct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) (x y : V → ℝ) (j : V) : ℝ :=
  ∑ i, G.adjMatrix ℝ i j * w i * (x i * y i)

private def coordinatePairing {V : Type*} [Fintype V] (w x : V → ℝ) :
    (V → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, w i * (x i * y i)
  map_add' y z := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_graphProduct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w x y : V → ℝ) :
    (∑ j, graphProduct G w x y j) =
      coordinatePairing (fun i => (∑ j, G.adjMatrix ℝ i j) * w i) x y := by
  unfold graphProduct
  rw [Finset.sum_comm]
  change (∑ i, ∑ j, G.adjMatrix ℝ i j * w i * (x i * y i)) =
    ∑ i, (∑ j, G.adjMatrix ℝ i j) * w i * (x i * y i)
  simp only [Finset.sum_mul]

private theorem pairing_square_eq_zero {V : Type*} [Fintype V] (w x : V → ℝ)
    (hw : ∀ i, 0 < w i) (h : coordinatePairing w x x = 0) : x = 0 := by
  change (∑ i, w i * (x i * x i)) = 0 at h
  have hnonneg (i : V) : 0 ≤ w i * (x i * x i) :=
    mul_nonneg (hw i).le (mul_self_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp h
  funext i
  have hx := hterm i (Finset.mem_univ i)
  exact (mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (hw i).ne'))

private theorem graph_hom_injective {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (s t : V → ℝ) (hs : ∀ v, 0 < s v) (ht : ∀ v, 0 < t v)
    (f : (V → ℝ) →ₗ[ℝ] (V → ℝ))
    (hf : ∀ x y, f (graphProduct G s x y) = graphProduct G t (f x) (f y))
    (hne : f ≠ 0) : Function.Injective f := by
  let unit (i : V) : V → ℝ := Pi.single i 1
  let F (i : V) := f (unit i)
  let w (i : V) := (∑ j, G.adjMatrix ℝ i j) * t i
  have hw (i : V) : 0 < w i := by
    apply mul_pos _ (ht i)
    have hdeg : 0 < G.degree i := hG.preconnected.degree_pos_of_nontrivial i
    have hm : (∑ j, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
      simpa [Matrix.mulVec, dotProduct] using
        SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i)
    rw [hm]
    exact_mod_cast hdeg
  have horth (i j : V) (hij : i ≠ j) : coordinatePairing w (F i) (F j) = 0 := by
    have hu : graphProduct G s (unit i) (unit j) = 0 := by
      funext k
      change (∑ v, G.adjMatrix ℝ v k * s v * (unit i v * unit j v)) = 0
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : v = i
      · subst v
        simp [unit, hij]
      · simp [unit, hv]
    have h := hf (unit i) (unit j)
    rw [hu, map_zero] at h
    change 0 = graphProduct G t (F i) (F j) at h
    rw [← sum_graphProduct G t]
    simp [← h]
  have hdecomp (x : V → ℝ) : f x = ∑ i, x i • F i := by
    have he : (∑ i, x i • unit i) = x := by
      funext j
      simp [unit, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← he, map_sum]
    simp only [map_smul]
    rw [he]
  have hextract (i : V) (x : V → ℝ) :
      coordinatePairing w (F i) (f x) = x i * coordinatePairing w (F i) (F i) := by
    rw [hdecomp, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [horth i j hij.symm]
    · simp
  have hprop (i j : V) (hij : G.Adj i j) (hi : F i = 0) : F j = 0 := by
    let x := graphProduct G s (unit i) (unit i)
    have he : f x = 0 := by
      change f (graphProduct G s (unit i) (unit i)) = 0
      rw [hf]
      change graphProduct G t (F i) (F i) = 0
      rw [hi]
      funext k
      simp [graphProduct]
    have hx : x j = s i := by
      change (∑ v, G.adjMatrix ℝ v j * s v * (unit i v * unit i v)) = s i
      rw [Finset.sum_eq_single i]
      · simp [unit, SimpleGraph.adjMatrix_apply, hij]
      · intro v _ hv
        simp [unit, hv]
      · simp
    have hh := hextract j x
    rw [he, map_zero, hx] at hh
    exact pairing_square_eq_zero w (F j) hw ((mul_eq_zero.mp hh.symm).resolve_left (hs i).ne')
  have hF (i : V) : F i ≠ 0 := by
    intro hi
    have hwalk {u v : V} (P : G.Walk u v) : F u = 0 → F v = 0 := by
      induction P with
      | nil => exact id
      | cons h _ ih => exact fun hzero => ih (hprop _ _ h hzero)
    have hall (j : V) : F j = 0 := by
      obtain ⟨P⟩ := hG i j
      exact hwalk P hi
    apply hne
    ext x j
    simp [hdecomp, hall]
  intro x y h
  funext i
  have hr := congrArg (coordinatePairing w (F i)) h
  rw [hextract i x, hextract i y] at hr
  exact mul_right_cancel₀
    (fun hzero => hF i (pairing_square_eq_zero w (F i) hw hzero)) hr

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ _ G _ hG
  dsimp only
  let s : V → ℝ := fun _ => 1
  let t : V → ℝ := fun i => (G.degree i : ℝ)⁻¹
  have hs (i : V) : 0 < s i := zero_lt_one
  have ht (i : V) : 0 < t i := by
    have hh := hG.preconnected.degree_pos_of_nontrivial i
    exact inv_pos.mpr (by exact_mod_cast hh)
  have he₁ (x y : V → ℝ) : graphProduct G s x y =
      fun j => ∑ i, G.adjMatrix ℝ i j * (x i * y i) := by
    funext j
    simp [graphProduct, s]
  have he₂ (x y : V → ℝ) : graphProduct G t x y =
      fun j => ∑ i, (G.adjMatrix ℝ i j / (G.degree i : ℝ)) * (x i * y i) := by
    funext j
    simp [graphProduct, t, div_eq_mul_inv]
  intro hiso
  constructor <;> intro f hf <;> by_contra hne
  · have hpres x y : f (graphProduct G s x y) = graphProduct G t (f x) (f y) := by
      rw [he₁, he₂]
      exact hf x y
    let e := LinearEquiv.ofInjectiveEndo f (graph_hom_injective G hG s t hs ht f hpres hne)
    exact hiso ⟨e, fun x y => hf x y⟩
  · have hpres x y : f (graphProduct G t x y) = graphProduct G s (f x) (f y) := by
      rw [he₂, he₁]
      exact hf x y
    let e := LinearEquiv.ofInjectiveEndo f (graph_hom_injective G hG t s ht hs f hpres hne)
    apply hiso
    refine ⟨e.symm, fun x y => e.injective ?_⟩
    rw [← he₁ x y, ← he₂ (e.symm x) (e.symm y)]
    rw [e.apply_symm_apply]
    have h := hpres (e.symm x) (e.symm y)
    change e (graphProduct G t (e.symm x) (e.symm y)) =
      graphProduct G s (e (e.symm x)) (e (e.symm y)) at h
    simpa using h.symm
