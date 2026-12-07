import YesMetaZFC.Model.Arithmetic.PA.HistoryUniqueness

/-! # 模型内有限步行的截取

用已有的 β 计算历史记录时刻和节点。取前缀保留原码；删除第一步时，
用 PA 的有限序列编码将第 i+1 项重新编为第 i 项，长度可为非标准数。
-/
namespace YesMetaZFC.Model.Arithmetic.PA.Walk
open Logic FirstOrder
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "N" => Logic.Arithmetic.sort_m.num
variable {ℳ : Structure.{0,0,0,u} σ}
local_alias "D" => num_l ℳ

noncomputable abbrev walk_l (E : D → D → D → Prop) (x n y : D) : Prop :=
  History.graph_l (fun s a => a = s) (fun _ => E) x n y

theorem prefix_m (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
    {E : D → D → D → Prop} {x n y k : D} (h : walk_l E x n y) (hk : le_l k n) :
    ∃ z, walk_l E x k z := by
  obtain_dep ⟨b, c, h₀, _, hs⟩ := h
  obtain_dep ⟨z, hz⟩ := Beta.total_m hPA b c k
  exact_pack ⟨z, b, c, h₀, hz, fun i hi => hs i (lt_le_trans_m (PA.qf_models_m hPA) hi hk)⟩

theorem zero_end_m (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
    {E : D → D → D → Prop} {x y : D} (h : walk_l E x (zero_l ℳ) y) : y = x := by
  obtain_dep ⟨b, c, ⟨_, rfl, h₀⟩, hy, _⟩ := h
  exact Beta.unique_m hPA hy h₀

theorem last_m (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
    {E : D → D → D → Prop} {x n y : D} (h : walk_l E x (succ_l n) y) :
    ∃ a, walk_l E x n a ∧ E n a y := by
  obtain_dep ⟨b, c, h₀, hy, hs⟩ := h
  have hn := (lt_succ_m (PA.qf_models_m hPA)).mpr (le_refl_m (PA.q_models_m hPA) n)
  obtain_dep ⟨a, d, ha, hd, he⟩ := hs n hn
  exact ⟨a, ⟨b, c, h₀, ha, fun j hj => hs j (lt_trans_m (PA.qf_models_m hPA) hj hn)⟩,
    Beta.unique_m hPA hd hy ▸ he⟩

private theorem tail_code_m (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m) (b c n : D) :
    ∃ d e, ∀ i, lt_l i n → ∀ a, Beta.graph_l d e i a ↔ Beta.graph_l b c (succ_l i) a := by
  let φ : OpenFormula σ [N, N, N, N] :=
    Logic.Arithmetic.Beta.graph_m (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here))))
      (Logic.Arithmetic.succ_m (.fvar (.there .here))) (.fvar .here)
  let η := (Env.empty (M := ℳ)).pushFree c |>.pushFree b
  have hφ (i a : D) : φ.satisfies ((η.pushFree i).pushFree a) ↔ Beta.graph_l b c (succ_l i) a :=
    Beta.graph_sat_m _ _ _ _ _
  obtain_dep ⟨d, e, hd⟩ := Beta.sequence_m hPA φ η n (by
    intro i _
    obtain_dep ⟨a, ha⟩ := Beta.total_m hPA b c (succ_l i)
    exact ⟨a, (hφ _ _).mpr ha, fun z hz => Beta.unique_m hPA ((hφ _ _).mp hz) ha⟩)
  exact ⟨d, e, fun i hi a => (hd i hi a).trans (hφ i a)⟩

/-- 对与时刻无关的边，非空步行可拆为第一条边和其后的整段步行。 -/
theorem tail_m (hPA : Theory.Models ℳ Logic.Arithmetic.PA.theory_m)
    {E : D → D → Prop} {x n y : D} (h : walk_l (fun _ => E) x (succ_l n) y) :
    ∃ z, E x z ∧ walk_l (fun _ => E) z n y := by
  obtain_dep ⟨b, c, ⟨_, rfl, h₀⟩, hn, hs⟩ := h
  have h0n := (lt_succ_m (PA.qf_models_m hPA)).mpr (zero_le_m (PA.qf_models_m hPA) n)
  obtain_dep ⟨a, z, ha, hz, hxz⟩ := hs (zero_l ℳ) h0n
  cases Beta.unique_m hPA ha h₀
  obtain_dep ⟨d, e, hd⟩ := tail_code_m hPA b c (succ_l n)
  refine_pack ⟨z, hxz, d, e, ⟨z, rfl, (hd _ h0n z).mpr hz⟩,
    (hd _ ((lt_succ_m (PA.qf_models_m hPA)).mpr (le_refl_m (PA.q_models_m hPA) n)) _).mpr hn, ?_⟩
  intro i hi
  have hsi := (succ_le_succ_m (PA.qf_models_m hPA)).mpr hi
  obtain_dep ⟨v, w, hv, hw, hvw⟩ := hs (succ_l i) hsi
  exact ⟨v, w, (hd i ((lt_succ_m (PA.qf_models_m hPA)).mpr (lt_le_m (PA.qf_models_m hPA) hi)) v).mpr hv,
    (hd (succ_l i) hsi w).mpr hw, hvw⟩

end YesMetaZFC.Model.Arithmetic.PA.Walk
