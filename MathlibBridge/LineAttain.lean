import LineAdjacent

/-! # 交错符号在同一日程中同时消掉全部隐藏读数 -/

open Filter Topology
open YesMetaZFC.SetTheory.Supertasks
open YesMetaZFC.SetTheory.Supertasks.Velleman hiding left_l split_l zero_l
open YesMetaZFC.SetTheory.Supertasks.Peak

namespace YesMetaZFC.PeakLimits
noncomputable section
universe u
variable {I : Type u}

open MeasureTheory

variable {s : ℕ → ℝ} {c : Codes} {f p w : Plan} {t : ℝ} {A : Set ℝ}
  {i j d n k : ℕ}

theorem line_marker_l (s : ℕ → ℝ) (c : Codes) (n d j : ℕ) :
    lineTable_l s c n (digit d j) = sign_l n * coded_l s c n (digit d j) := by
  unfold lineTable_l coded_l
  split
  · simp [signedRow_l,row_l,page_l,frame_l,digit,mul_ite]
  simp [aux_l,digit,guard]

theorem pair_line_l (inc : Strict_l p) (m : ∀ n, p n%4 = 0)
    (alt : ∀ n, sign_l (p n) = parity_l n) (lim : Tendsto (s ∘ p) atTop (𝓝 t))
    (word : Tendsto (c ∘ p) atTop (𝓝 w)) :
    Uniform_l (fun n z => lineTable_l s c (p n) z + lineTable_l s c (p (n+1)) z)
      (line_l t) := by
  intro ε h
  obtain ⟨n,b⟩ := hidden_limit_l inc m lim word (ε/2) (half_pos h)
  obtain ⟨k,g⟩ := Metric.tendsto_atTop.mp lim (ε/2) (half_pos h)
  refine ⟨n+k,fun l r i => ?_⟩
  match i with
  | .inl 0 => norm_num [lineTable_l,m,signedRow_l,page_l,line_l,h]
  | .inl 1 =>
    have e := g l (by omega)
    have z := g (l+1) (by omega)
    simp only [Real.dist_eq,Function.comp_apply,abs_lt] at e z
    simp only [lineTable_l,m,ite_true,signedRow_l,page_l,line_l,abs_lt]
    constructor <;> linarith
  | .inl (_+2) => simp [lineTable_l,m,signedRow_l,page_l,line_l,h]
  | .inr (d,j) =>
    change |lineTable_l s c (p l) (digit d j)+lineTable_l s c (p (l+1)) (digit d j)-_| < ε
    have neg : sign_l (p (l+1)) = -sign_l (p l) := by rw [alt,alt,flip_l]
    rw [line_marker_l,line_marker_l,neg,line_l,page_l,mul_zero,sub_zero,neg_mul,
      ← sub_eq_add_neg,← mul_sub,abs_mul,sign_abs_l,one_mul]
    have lo := b l (by omega) (digit d j)
    have hi := b (l+1) (by omega) (digit d j)
    simp only [Function.comp_apply,abs_lt] at lo hi ⊢
    constructor <;> linarith

theorem LineSource_l.attain_l (src : LineSource_l A s c) (h : t ∈ A) :
    ∃ f, Good_l 3 f ∧ Uniform_l (read_l (lineTable_l s c) f) (line_l t) :=
  let ⟨_,_,inc,m,alt,lim,word⟩ := src.lift t h
  adjacent_l inc src.line_bound_l (pair_line_l inc m alt lim word)

theorem LineSource_l.coordinate_l (src : LineSource_l A s c) (h : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ f, Good_l 3 f ∧ Weak_l (read_l (lineTable_l s c) f) (line_l t) := by
  obtain ⟨p,inc,m,lim,esc⟩ := src.shift t h
  apply double_weak_l (L := page_l t (fun _ _ => 0)) inc src.line_bound_l
  · intro i
    match i with
    | .inl 1 => exact (abs_of_nonneg h.1).le.trans h.2
    | .inl 0 | .inl (_+2) | .inr _ => simp [page_l]
  intro i
  match i with
  | .inl 1 =>
    simpa only [Function.comp_def,lineTable_l,m,ite_true,signedRow_l,page_l] using lim
  | .inl 0 | .inl (_+2) =>
    simp only [Function.comp_def,lineTable_l,m,ite_true,signedRow_l,page_l]
    exact tendsto_const_nhds
  | .inr (d,j) =>
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop j] with n k
    have ne : p n ≠ j := by have := inc.high_l n; omega
    simp [lineTable_l,m,signedRow_l,page_l,esc,ne]

end
end YesMetaZFC.PeakLimits
