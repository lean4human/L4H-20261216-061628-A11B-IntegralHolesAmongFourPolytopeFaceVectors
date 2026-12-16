import Target
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

open Finset

theorem m316_mem_faces {d : ℕ} {S T : Finset (Pt316 d)} {k : ℕ} :
    T ∈ faces316 S k ↔ T ⊆ S ∧ supporting316 S T ∧ dim316 T = k := by
  classical
  unfold faces316
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-! Six vertices span at most fifteen edges -/

/-- A face of a face is a face. -/
theorem m316_face_trans {d : ℕ} {S T U : Finset (Pt316 d)} (hUT : U ⊆ T)
    (h1 : supporting316 S T) (h2 : supporting316 T U) : supporting316 S U := by
  classical
  obtain ⟨-, L, a, hL, hLT⟩ := h1
  obtain ⟨hU, M, b, hM, hMU⟩ := h2
  refine ⟨hU, ?_⟩
  -- a common positive step for the finitely many points outside `T`
  have hstep : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, x ∉ T → e * (M x - b) < a - L x := by
    have key : ∀ R : Finset (Pt316 d), (∀ x ∈ R, 0 < a - L x) →
        ∃ e : ℝ, 0 < e ∧ ∀ x ∈ R, e * (M x - b) < a - L x := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert y R _ ih =>
        intro hR
        obtain ⟨e, he, hR'⟩ := ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
        have hy := hR y (Finset.mem_insert_self _ _)
        refine ⟨min e ((a - L y) / (2 * (|M y - b| + 1))), lt_min he (by positivity), ?_⟩
        intro x hx
        have hm1 := min_le_left e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm2 := min_le_right e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm0 : 0 < min e ((a - L y) / (2 * (|M y - b| + 1))) := lt_min he (by positivity)
        set m := min e ((a - L y) / (2 * (|M y - b| + 1)))
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have h1 : m * (M x - b) ≤ m * (|M x - b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M x - b)]) hm0.le
          have h2 : m * (|M x - b| + 1) ≤ (a - L x) / 2 := by
            have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ |M x - b| + 1)
            refine this.trans (le_of_eq ?_)
            field_simp
          linarith
        · have h1 := hR' x hx
          have h3 := hR x (Finset.mem_insert_of_mem hx)
          rcases le_or_gt (M x - b) 0 with h | h
          · nlinarith
          · nlinarith
    obtain ⟨e, he, h⟩ := key (S.filter fun x => x ∉ T) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hL x hx.1
      have h2 : L x ≠ a := fun h => hx.2 ((hLT x hx.1).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith)
    exact ⟨e, he, fun x hx hxT => h x (Finset.mem_filter.2 ⟨hx, hxT⟩)⟩
  obtain ⟨e, he, hstep⟩ := hstep
  refine ⟨L + e • M, a + e * b, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · have := hM x hxT
      have := (hLT x hx).1 hxT
      nlinarith
    · have := hstep x hx hxT
      nlinarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · rw [hMU x hxT, (hLT x hx).1 hxT]
      constructor
      · intro h; rw [h]
      · intro h
        have : e * (M x - b) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h he.ne'
        · linarith
    · have := hstep x hx hxT
      constructor
      · intro h; exact absurd (hUT h) hxT
      · intro h; nlinarith

/-- The points of a one-dimensional set lie on the line through two of them. -/
theorem m316_on_line {d : ℕ} {T : Finset (Pt316 d)} (hT : dim316 T = 1) {x y s : Pt316 d}
    (hx : x ∈ T) (hy : y ∈ T) (hs : s ∈ T) (hxy : x ≠ y) : ∃ c : ℝ, s - x = c • (y - x) := by
  have h1 : y - x ∈ vectorSpan ℝ (T : Set (Pt316 d)) := by
    simpa using vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx)
  have h2 : s - x ∈ vectorSpan ℝ (T : Set (Pt316 d)) := by
    simpa using vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs) (Finset.mem_coe.2 hx)
  have h0 : (⟨y - x, h1⟩ : vectorSpan ℝ (T : Set (Pt316 d))) ≠ 0 := by
    intro h
    exact hxy (sub_eq_zero.1 (congrArg Subtype.val h)).symm
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hT h0 ⟨s - x, h2⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Every one-dimensional set has two different extreme points. -/
theorem m316_two_ends {d : ℕ} {T : Finset (Pt316 d)} (hne : T.Nonempty) (hT : dim316 T = 1) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ supporting316 T {x} ∧ supporting316 T {y} := by
  classical
  have hex : ∃ x ∈ T, ∃ y ∈ T, x ≠ y := by
    by_contra h
    push Not at h
    have hs : (T : Set (Pt316 d)).Subsingleton := fun x hx y hy => h x hx y hy
    have : vectorSpan ℝ (T : Set (Pt316 d)) = ⊥ := vectorSpan_of_subsingleton ℝ hs
    unfold dim316 at hT
    rw [this, finrank_bot] at hT
    exact zero_ne_one hT
  obtain ⟨p, hp, q, hq, hpq⟩ := hex
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
    by_contra h
    push Not at h
    exact hpq (funext h)
  have hinj : ∀ x ∈ T, ∀ y ∈ T, x j = y j → x = y := by
    intro x hx y hy hxyj
    by_contra hxy
    obtain ⟨c, hc⟩ := m316_on_line hT hx hy hp hxy
    obtain ⟨c', hc'⟩ := m316_on_line hT hx hy hq hxy
    have e1 := congrFun hc j
    have e2 := congrFun hc' j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxyj, sub_self, mul_zero] at e1 e2
    exact hj (by linarith)
  obtain ⟨x, hx, hxm⟩ := T.exists_min_image (fun z => z j) hne
  obtain ⟨y, hy, hym⟩ := T.exists_max_image (fun z => z j) hne
  refine ⟨x, hx, y, hy, ?_, ?_, ?_⟩
  · rintro rfl
    exact hj (le_antisymm ((hym p hp).trans (hxm q hq)) ((hym q hq).trans (hxm p hp)))
  · refine ⟨Finset.singleton_nonempty _, -LinearMap.proj j, -x j, ?_, ?_⟩
    · intro z hz
      have := hxm z hz
      simpa using this
    · intro z hz
      simp only [Finset.mem_singleton, LinearMap.neg_apply, LinearMap.proj_apply, neg_inj]
      exact ⟨fun h => by rw [h], fun h => hinj z hz x hx h⟩
  · refine ⟨Finset.singleton_nonempty _, LinearMap.proj j, y j, ?_, ?_⟩
    · intro z hz
      exact hym z hz
    · intro z hz
      simp only [Finset.mem_singleton, LinearMap.proj_apply]
      exact ⟨fun h => by rw [h], fun h => hinj z hz y hy h⟩

theorem m316_dim_singleton {d : ℕ} (x : Pt316 d) : dim316 ({x} : Finset (Pt316 d)) = 0 := by
  unfold dim316
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

/-- The number of edges is at most the number of pairs of vertices. -/
theorem m316_edges_le {d : ℕ} (S : Finset (Pt316 d)) : f316 S 1 ≤ (f316 S 0).choose 2 := by
  classical
  set V : Finset (Pt316 d) := S.filter fun x => supporting316 S {x} with hV
  have hV0 : V.card ≤ f316 S 0 := by
    unfold f316
    refine Finset.card_le_card_of_injOn (fun x => {x}) ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (m316_mem_faces.2
        ⟨Finset.singleton_subset_iff.2 hx'.1, hx'.2, m316_dim_singleton x⟩)
    · intro x _ y _ h
      exact Finset.singleton_injective h
  have hends : ∀ T ∈ faces316 S 1, ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ V ∧ y ∈ V := by
    intro T hT
    obtain ⟨hTS, hsup, hdim⟩ := m316_mem_faces.1 hT
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := m316_two_ends hsup.1 hdim
    exact ⟨x, hx, y, hy, hxy,
      Finset.mem_filter.2 ⟨hTS hx, m316_face_trans (Finset.singleton_subset_iff.2 hx) hsup h1⟩,
      Finset.mem_filter.2 ⟨hTS hy, m316_face_trans (Finset.singleton_subset_iff.2 hy) hsup h2⟩⟩
  choose! a ha b hb hab haV hbV using hends
  have hsub : ∀ T ∈ faces316 S 1, ∀ T' ∈ faces316 S 1,
      ({a T, b T} : Finset (Pt316 d)) = {a T', b T'} → T ⊆ T' := by
    intro T hT T' hT' h s hs
    obtain ⟨hTS, -, hdim⟩ := m316_mem_faces.1 hT
    obtain ⟨-, ⟨-, L, c, -, hLT⟩, -⟩ := m316_mem_faces.1 hT'
    have hpair : ∀ z ∈ ({a T, b T} : Finset (Pt316 d)), z ∈ T' := by
      intro z hz
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha T' hT'
      · exact hb T' hT'
    have h1 := (hLT _ (hTS (ha T hT))).1 (hpair _ (by simp))
    have h2 := (hLT _ (hTS (hb T hT))).1 (hpair _ (by simp))
    obtain ⟨r, hr⟩ := m316_on_line hdim (ha T hT) (hb T hT) hs (hab T hT)
    refine (hLT s (hTS hs)).2 ?_
    have h3 := congrArg L hr
    rw [map_sub, map_smul, map_sub, h1, h2, sub_self, smul_zero] at h3
    linarith
  have hle : f316 S 1 ≤ (V.powersetCard 2).card := by
    unfold f316
    refine Finset.card_le_card_of_injOn (fun T => {a T, b T}) ?_ ?_
    · intro T hT
      have hT := Finset.mem_coe.1 hT
      refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (hab T hT)⟩)
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact haV T hT
      · exact hbV T hT
    · intro T hT T' hT' h
      have hT := Finset.mem_coe.1 hT
      have hT' := Finset.mem_coe.1 hT'
      exact Finset.Subset.antisymm (hsub T hT T' hT' h) (hsub T' hT' T hT h.symm)
  rw [Finset.card_powersetCard] at hle
  exact hle.trans (Nat.choose_le_choose 2 hV0)

/-! Points on the moment curve -/

/-- The point of the moment curve with parameter `t`. -/
noncomputable def m316_P (t : ℕ) : Pt316 4 := fun j => (t : ℝ) ^ (j.val + 1)

theorem m316_P_inj : Function.Injective m316_P := by
  intro s t h
  have := congrFun h 0
  simp only [m316_P, Fin.val_zero, zero_add, pow_one] at this
  exact_mod_cast this

open Classical in
/-- The points with parameters in `I`. -/
noncomputable def m316_C (I : Finset ℕ) : Finset (Pt316 4) := I.image m316_P

theorem m316_mem_C {I : Finset ℕ} {t : ℕ} : m316_P t ∈ m316_C I ↔ t ∈ I := by
  classical
  unfold m316_C
  exact ⟨fun h => by obtain ⟨s, hs, e⟩ := Finset.mem_image.1 h; exact m316_P_inj e ▸ hs,
    fun h => Finset.mem_image_of_mem _ h⟩

theorem m316_exists_of_mem_C {I : Finset ℕ} {x : Pt316 4} (h : x ∈ m316_C I) : ∃ t ∈ I, m316_P t = x := by
  classical
  unfold m316_C at h
  exact Finset.mem_image.1 h

theorem m316_C_mono {I J : Finset ℕ} (h : I ⊆ J) : m316_C I ⊆ m316_C J := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
  exact m316_mem_C.2 (h ht)

theorem m316_C_inj : Function.Injective m316_C := by
  intro I J h
  ext t
  rw [← m316_mem_C, h, m316_mem_C]

theorem m316_dim_mono {d : ℕ} {S T : Finset (Pt316 d)} (h : S ⊆ T) : dim316 S ≤ dim316 T := by
  unfold dim316
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.2 h))

theorem m316_dim_le {d : ℕ} (S : Finset (Pt316 d)) : dim316 S ≤ d := by
  unfold dim316
  exact (Submodule.finrank_le _).trans (by simp)

/-- At most five points of the curve are affinely independent. -/
theorem m316_dim_C {I : Finset ℕ} {m : ℕ} (hI : I.card = m + 1) (hm : m ≤ 4) : dim316 (m316_C I) = m := by
  classical
  let e := I.equivFinOfCardEq hI
  let g : Fin (m + 1) → ℕ := fun i => (e.symm i).val
  have hg : Function.Injective g := fun i j h => e.symm.injective (Subtype.ext h)
  have hind : AffineIndependent ℝ fun i => m316_P (g i) := by
    rw [affineIndependent_iff]
    intro s w hw0 hw i hi
    let v : Fin (m + 1) → ℝ := fun i => if i ∈ s then w i else 0
    have hv : v = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
        (f := fun i => (g i : ℝ)) (fun i j h => hg (Nat.cast_injective h)) ?_
      intro k
      have hs : ∑ j, v j * (g j : ℝ) ^ (k : ℕ) = ∑ j ∈ s, w j * (g j : ℝ) ^ (k : ℕ) := by
        simp only [v, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hs]
      rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
      · simpa [h0] using hw0
      · have hk : (k : ℕ) - 1 < 4 := by have := k.isLt; omega
        have := congrFun hw ⟨(k : ℕ) - 1, hk⟩
        simp only [Finset.sum_apply, Pi.smul_apply, m316_P, smul_eq_mul, Pi.zero_apply] at this
        rw [Nat.sub_add_cancel h0] at this
        exact this
    have := congrFun hv i
    simpa [v, hi] using this
  have hr : (m316_C I : Set (Pt316 4)) = Set.range fun i => m316_P (g i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C (Finset.mem_coe.1 hx)
      exact ⟨e ⟨t, ht⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_coe.2 (m316_mem_C.2 (e.symm i).2)
  unfold dim316
  rw [hr]
  exact hind.finrank_vectorSpan (by simp)

theorem m316_dim_C_ge {I : Finset ℕ} (hI : 5 ≤ I.card) : dim316 (m316_C I) = 4 := by
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hI
  exact le_antisymm (m316_dim_le _) ((m316_dim_C hJc le_rfl).symm.le.trans (m316_dim_mono (m316_C_mono hJ)))

/-- Faces of dimension below four are supporting sets of at most four points. -/
theorem m316_count {n : ℕ} (G : Finset ℕ → Prop) [DecidablePred G]
    (h : ∀ I ∈ (range n).powerset, 1 ≤ I.card → I.card ≤ 4 →
      (G I ↔ supporting316 (m316_C (range n)) (m316_C I))) {k : ℕ} (hk : k < 4) :
    f316 (m316_C (range n)) k = (((range n).powersetCard (k + 1)).filter G).card := by
  classical
  unfold f316
  rw [← Finset.card_image_of_injective _ m316_C_inj]
  congr 1
  ext T
  rw [m316_mem_faces, Finset.mem_image]
  constructor
  · rintro ⟨hT, hsup, hdim⟩
    let I := (range n).filter fun t => m316_P t ∈ T
    have hIT : m316_C I = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
        exact (Finset.mem_filter.1 ht).2
      · intro hx
        obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C (hT hx)
        exact m316_mem_C.2 (Finset.mem_filter.2 ⟨ht, hx⟩)
    have hIn : I ⊆ range n := Finset.filter_subset _ _
    have h1 : 1 ≤ I.card := by
      obtain ⟨x, hx⟩ := hsup.1
      rw [← hIT] at hx
      obtain ⟨t, ht, -⟩ := m316_exists_of_mem_C hx
      exact Finset.card_pos.2 ⟨t, ht⟩
    have h5 : I.card ≤ 4 := by
      by_contra h5
      have := m316_dim_C_ge (I := I) (by omega)
      rw [hIT] at this
      omega
    have hc : I.card = k + 1 := by
      have := m316_dim_C (I := I) (m := I.card - 1) (by omega) (by omega)
      rw [hIT] at this
      omega
    refine ⟨I, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hIn, hc⟩, ?_⟩, hIT⟩
    rw [h I (Finset.mem_powerset.2 hIn) h1 h5, hIT]
    exact hsup
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨hI, hG⟩ := Finset.mem_filter.1 hI
    obtain ⟨hIn, hc⟩ := Finset.mem_powersetCard.1 hI
    exact ⟨m316_C_mono hIn, (h I (Finset.mem_powerset.2 hIn) (by omega) (by omega)).1 hG,
      m316_dim_C hc (by omega)⟩

/-- A quartic with roots `a, b, c, d` at the parameter `t`. -/
def m316_Q (a b c d t : ℕ) : ℤ := ((t : ℤ) - a) * ((t : ℤ) - b) * ((t : ℤ) - c) * ((t : ℤ) - d)

/-- A quartic that does not change sign and vanishes exactly on `I`. -/
def m316_good (n : ℕ) (I : Finset ℕ) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, ∃ d ∈ I,
    ((∀ t ∈ range n, 0 ≤ m316_Q a b c d t) ∨ ∀ t ∈ range n, m316_Q a b c d t ≤ 0) ∧
      ∀ t ∈ range n, (t ∈ I ↔ m316_Q a b c d t = 0)

instance (n : ℕ) : DecidablePred (m316_good n) := fun I => by unfold m316_good; infer_instance

theorem m316_good_supporting {n : ℕ} {I : Finset ℕ} (h : m316_good n I) :
    supporting316 (m316_C (range n)) (m316_C I) := by
  obtain ⟨a, ha, b, -, c, -, d, -, hs, hz⟩ := h
  refine ⟨⟨m316_P a, m316_mem_C.2 ha⟩, ?_⟩
  -- the linear part of the quartic
  let L : Pt316 4 →ₗ[ℝ] ℝ :=
    (-((a : ℝ) * b * c + a * b * d + a * c * d + b * c * d)) • LinearMap.proj 0 +
    ((a : ℝ) * b + a * c + a * d + b * c + b * d + c * d) • LinearMap.proj 1 +
    (-((a : ℝ) + b + c + d)) • LinearMap.proj 2 + (1 : ℝ) • LinearMap.proj 3
  have hL : ∀ t : ℕ, L (m316_P t) = (m316_Q a b c d t : ℝ) - (a : ℝ) * b * c * d := by
    intro t
    simp only [L, m316_P, m316_Q, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    push_cast
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    ring
  rcases hs with hs | hs
  · refine ⟨-L, (a : ℝ) * b * c * d, ?_, ?_⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
      have : (0 : ℝ) ≤ m316_Q a b c d t := by exact_mod_cast hs t ht
      rw [LinearMap.neg_apply, hL]
      linarith
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
      rw [m316_mem_C, hz t ht, LinearMap.neg_apply, hL]
      constructor
      · intro h; rw [h]; push_cast; ring
      · intro h
        have : (m316_Q a b c d t : ℝ) = 0 := by linarith
        exact_mod_cast this
  · refine ⟨L, -((a : ℝ) * b * c * d), ?_, ?_⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
      have : (m316_Q a b c d t : ℝ) ≤ 0 := by exact_mod_cast hs t ht
      rw [hL]
      linarith
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := m316_exists_of_mem_C hx
      rw [m316_mem_C, hz t ht, hL]
      constructor
      · intro h; rw [h]; push_cast; ring
      · intro h
        have : (m316_Q a b c d t : ℝ) = 0 := by linarith
        exact_mod_cast this

/-- A relation between the eight points that annihilates every quartic. -/
def m316_W (s : ℤ) (u v t : ℕ) : ℤ := s * (-1) ^ t * (Nat.choose 7 t) * (((t : ℤ) - u) * ((t : ℤ) - v))

/-- A relation with nonnegative weights outside `I`, one of them positive. -/
def m316_bad (I : Finset ℕ) : Prop :=
  ∃ u ∈ range 8, ∃ v ∈ range 8, ∃ s ∈ ({1, -1} : Finset ℤ),
    (∀ t ∈ range 8, t ∉ I → 0 ≤ m316_W s u v t) ∧ ∃ t ∈ range 8, t ∉ I ∧ 0 < m316_W s u v t

instance : DecidablePred m316_bad := fun I => by unfold m316_bad; infer_instance

theorem m316_W_sum (s : ℤ) (u v : ℕ) (a : ℝ) (c : Fin 4 → ℝ) :
    ∑ t ∈ range 8, (m316_W s u v t : ℝ) * (a - ∑ j, c j * (t : ℝ) ^ (j.val + 1)) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_four, m316_W,
    show Nat.choose 7 0 = 1 from rfl, show Nat.choose 7 1 = 7 from rfl,
    show Nat.choose 7 2 = 21 from rfl, show Nat.choose 7 3 = 35 from rfl,
    show Nat.choose 7 4 = 35 from rfl, show Nat.choose 7 5 = 21 from rfl,
    show Nat.choose 7 6 = 7 from rfl, show Nat.choose 7 7 = 1 from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  push_cast
  ring

theorem m316_bad_not_supporting {I : Finset ℕ} (h : m316_bad I) :
    ¬ supporting316 (m316_C (range 8)) (m316_C I) := by
  rintro ⟨-, L, a, hL, hLI⟩
  obtain ⟨u, -, v, -, s, -, h0, t0, ht0, ht0I, hpos⟩ := h
  have hLP : ∀ t : ℕ, L (m316_P t) = ∑ j, L (Pi.single j 1) * (t : ℝ) ^ (j.val + 1) := by
    intro t
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ L (m316_P t)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext i
    simp [Pi.single_apply, eq_comm]
  have hsum := m316_W_sum s u v a fun j => L (Pi.single j 1)
  simp only [← hLP] at hsum
  have hnn : ∀ t ∈ range 8, 0 ≤ (m316_W s u v t : ℝ) * (a - L (m316_P t)) := by
    intro t ht
    by_cases hI : t ∈ I
    · rw [(hLI _ (m316_mem_C.2 ht)).1 (m316_mem_C.2 hI), sub_self, mul_zero]
    · exact mul_nonneg (by exact_mod_cast h0 t ht hI) (sub_nonneg.2 (hL _ (m316_mem_C.2 ht)))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum t0 ht0
  rcases mul_eq_zero.1 hz with h | h
  · have : m316_W s u v t0 = 0 := by exact_mod_cast h
    omega
  · exact ht0I (m316_mem_C.1 ((hLI _ (m316_mem_C.2 ht0)).2 (by linarith)))

/-! The two face vectors -/

theorem m316_dich8 : ∀ I ∈ (range 8).powerset, 1 ≤ I.card → I.card ≤ 4 → m316_bad I ∨ m316_good 8 I := by
  decide +kernel

theorem m316_dich5 : ∀ I ∈ (range 5).powerset, 1 ≤ I.card → I.card ≤ 4 → m316_good 5 I := by
  decide +kernel

theorem m316_f5 {k : ℕ} (hk : k < 4) : f316 (m316_C (range 5)) k = Nat.choose 5 (k + 1) := by
  rw [m316_count (fun _ => True) (fun I hI h1 h4 =>
    ⟨fun _ => m316_good_supporting (m316_dich5 I hI h1 h4), fun _ => trivial⟩) hk]
  simp

theorem m316_f8 {k : ℕ} (hk : k < 4) :
    f316 (m316_C (range 8)) k = (((range 8).powersetCard (k + 1)).filter fun I => ¬ m316_bad I).card :=
  m316_count (fun I => ¬ m316_bad I) (fun I hI h1 h4 =>
    ⟨fun h => m316_good_supporting ((m316_dich8 I hI h1 h4).resolve_left h),
      fun h hb => m316_bad_not_supporting hb h⟩) hk

theorem m316_c8 : (((range 8).powersetCard 1).filter fun I => ¬ m316_bad I).card = 8 := by
  decide +kernel
theorem m316_c28 : (((range 8).powersetCard 2).filter fun I => ¬ m316_bad I).card = 28 := by
  decide +kernel
theorem m316_c40 : (((range 8).powersetCard 3).filter fun I => ¬ m316_bad I).card = 40 := by
  decide +kernel
theorem m316_c20 : (((range 8).powersetCard 4).filter fun I => ¬ m316_bad I).card = 20 := by
  decide +kernel

theorem m316_mem5 : (![5, 10, 10, 5] : Fin 4 → ℝ) ∈ vectors316 := by
  refine ⟨m316_C (range 5), m316_dim_C_ge (by simp), fun i => ?_⟩
  rw [m316_f5 i.isLt]
  fin_cases i <;> norm_num [Nat.choose]

theorem m316_mem8 : (![8, 28, 40, 20] : Fin 4 → ℝ) ∈ vectors316 := by
  refine ⟨m316_C (range 8), m316_dim_C_ge (by simp), fun i => ?_⟩
  rw [m316_f8 i.isLt]
  fin_cases i
  · change (8 : ℝ) = _; erw [m316_c8]; norm_num
  · change (28 : ℝ) = _; erw [m316_c28]; norm_num
  · change (40 : ℝ) = _; erw [m316_c40]; norm_num
  · change (20 : ℝ) = _; erw [m316_c20]; norm_num


theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨![6, 16, 20, 10], ?_, ?_⟩
  · have h := (convex_convexHull ℝ vectors316) (subset_convexHull ℝ _ m316_mem5)
      (subset_convexHull ℝ _ m316_mem8) (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num)
    convert h using 1
    ext i
    fin_cases i <;> norm_num
  · rintro ⟨S, -, hS⟩
    have h0 : f316 S 0 = 6 := by
      have := hS 0
      simp at this
      exact_mod_cast this.symm
    have h1 : f316 S 1 = 16 := by
      have := hS 1
      simp at this
      exact_mod_cast this.symm
    have := m316_edges_le S
    rw [h0, h1] at this
    exact absurd this (by decide)
