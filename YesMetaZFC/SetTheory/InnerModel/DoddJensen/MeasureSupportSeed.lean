import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureDiagonal

/-! # 任意规范历史中的有限种子检验

按内部有限长度归纳。末值为第 i 个临界点时，把前缀拉回第 i 层，
用紧接着的后继读出截面。其后的箭头固定整列，因此结论同时适用于
后继与极限目标。源层的截面在第一次良基超幂中检验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

variable (Z₀ : M.Models ZF) in
private set_predicate Dj_seed_row_d / dj_seed_row_m (o G K F n) in M using Z₀, Z₀.1 :=
  ⟪∀ j b f E E' t, Rd_entry_d(j,b,K) → It_map_d(G,o,j,f) → Rd_entry_d(E,E',f) →
    Dj_seeds_d(K,j,b,n,t) → (t ∈ E' ↔ Nm_pow_value_d(n,F,E))⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (sample : Nm_sample_d I ω κ U) (zero : ∀ x, ¬ M.mem x o)
include h hw sample zero

private theorem seed_row_next_l {n m : M.Domain} (hn : M.mem n ω) (hm : M.SuccessorOf m n)
    (ih : Dj_seed_row_d z o G K U n) : Dj_seed_row_d z o G K U m := by
  intro j b f E E' t jb oj ee seeds
  have ord := h.diagram.order.ordinal
  obtain ⟨ho, hj⟩ := h.diagram.order.bound o j (h.diagram.map_bound_l oj)
  obtain_dep ⟨a₀, X₀, U₀, c₀, R₀, so⟩ := h.at_l ho
  obtain ⟨rfl, rfl, rfl⟩ := h.root o a₀ X₀ U₀ c₀ R₀ zero so
  obtain_dep ⟨T, W, d, S, sj⟩ := h.at_index_l jb
  obtain_dep ⟨s, a, fs, inc, _, above, app⟩ :=
    nm_append_read_l z (hw.members_areOrdinals k n hn) hm seeds.1 seeds.2.1
  obtain_dep ⟨i, ij, ia⟩ := seeds.2.2 n a ((app.2 n a).mpr (.inr ⟨rfl,rfl⟩))
  have hi := ord.transitive j hj i ij
  obtain_dep ⟨Y, N, c, R, si⟩ := h.at_index_l ia
  have fa := fs.retarget_l above
  have old : Dj_seeds_d z K i a n s := by
    refine ⟨fa, inc, fun l x lx => ?_⟩
    obtain_dep ⟨r, rj, rx⟩ := seeds.2.2 l x ((app.2 l x).mpr (.inl lx))
    have xa := above l x lx
    rcases (ord.mem hj).compare_eq_l z.1 rj ij with rfl | ri | ir
    · exact (KP.mem_irrefl_d k a (h.index_function.2 r x a rx ia ▸ xa)).elim
    · exact ⟨r, ri, rx⟩
    · have oa := (h.stages i a Y N c R si).1.ordinal
      exact (KP.mem_irrefl_d k a (oa.transitive x xa a (h.index_lt_l z ir ia rx))).elim
  -- 分解原箭头，在末种子出现的紧邻后继读取该列。
  obtain_dep ⟨l, _, il⟩ := KP.ordinal_successor_l k (ord.mem hi)
  have lj := dj_successor_le_l k (ord.mem hi) (ord.mem hj) il ij
  have hl := lj.elim (fun e => e.symm ▸ hj) (ord.transitive j hj l)
  obtain_dep ⟨v, A, M', e, R', sl⟩ := h.at_l hl
  obtain_dep ⟨u, iu, next⟩ := h.successor i l a Y N c R v A M' e R' il si sl
  have oi := (ord.compare_eq_l z.1 ho hi).imp_right (fun p => p.resolve_right (zero i))
  obtain_dep ⟨p, op⟩ := h.map_l ho hi oi
  obtain_dep ⟨q, lq⟩ := h.map_l hl hj lj
  obtain_dep ⟨g, ig⟩ := h.map_l hi hj (.inr ij)
  obtain_dep ⟨E₁, ep, eg⟩ := ((h.diagram.comp_graph_l op ig oj).2 E E').mp ee
  obtain_dep ⟨E₂, eu, eq⟩ := ((h.diagram.comp_graph_l iu lq ig).2 E₁ E').mp eg
  obtain_dep ⟨m', sm, mw⟩ := hw.1.2 n hn
  have mw := sm.eq z.1 hm ▸ mw
  have av := (dj_succ_stage_l z (h.stages i a Y N c R si).1 next).2.1
  have ov := (h.stages l v A M' e R' sl).1.ordinal
  have ft : Fn0_d m v t := seeds.1.retarget_l fun r x rx =>
    ((app.2 r x).mp rx).elim (fun sx => ov.transitive a av x (above r x sx)) (fun p => p.2.symm ▸ av)
  have later := h.mem_iff_l lq (h.fixed_tuple_l z lq sl sj hw mw ft) eq
  -- 源层收集实际截面，连同谓词迹一起搬到第 i 层。
  have st := (h.stages o a₀ X₀ U₀ c₀ R₀ so).1
  obtain_dep ⟨β, ob, lev⟩ := st.level
  have tr := ja_value_trans_l (ZF.models_kpi_l z) lev
  have nk := hw.subset_limitOrdinal k st.limit_l n hn
  have fp := h.arrow_function_l op so si
  obtain_dep ⟨P, px, space⟩ := ja_finite_space_l z hw ob lev st.index hn
  obtain_dep ⟨H, J, B, hx, jx, bx, cut, tab⟩ := ja_last_table_l z ob lev st.index
    (tr a₀ st.index n nk) px (fp.input_mem_of_pairMember ep)
  obtain_dep ⟨P', _, pp⟩ := fp.2.2 P px
  obtain_dep ⟨H', hy, hh⟩ := fp.2.2 H hx
  obtain_dep ⟨J', _, jj⟩ := fp.2.2 J jx
  obtain_dep ⟨B', _, bb⟩ := fp.2.2 B bx
  have sp := (h.tuple_space_l z op so si hw hn space pp s).mpr (fn0_function_l k fa)
  have row := h.last_table_l z op so si nk pp ep hh jj bb tab
  have add := ra_fs_append_of_l k (fn0_function_l k fs).1.1 app.1.1 app.2
  have seed := h.last_seed_l z iu si sl hw hn next hy (h.cut_image_l z op so si hh jj cut) row eu sp fa add
  exact later.symm.trans (seed.trans ((ih i a p B B' s ia op bb old).trans
    (tab.measure_l Z hw st sample hn hm space bx (fp.input_mem_of_pairMember ep) (tr H hx) cut).symm))

/-- 历史任一阶段的递增临界点列落入原集合的像，当且仅当该集合在某个测度一集上齐次。 -/
theorem measure_seed_l {n j b f E E' t : M.Domain} (hn : M.mem n ω)
    (jb : Rd_entry_d j b K) (oj : It_map_d G o j f) (ee : Rd_entry_d E E' f)
    (seeds : Dj_seeds_d z K j b n t) : M.mem t E' ↔ Nm_large_d z n E U := by
  let ρ : Env M 4 := ⟨fun l => [o,G,K,U].get l, fun _ => o⟩
  let φ : UnarySchema 4 := ⟨closedₛ dj_seed_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  have sat m : φ.denote ρ m ↔ Dj_seed_row_d z o G K U m := readₛ dj_seed_row_sat_l z ..
  suffices Dj_seed_row_d z o G K U n from this j b f E E' t jb oj ee seeds
  apply (sat n).mp (hw.induction _ (ZF.separation_exists_d z φ ρ ω) ?_ ?_ n hn)
  · intro r empty
    apply (sat r).mpr
    intro j b f E E' t jb oj ee ts
    have ho := (h.diagram.order.bound o j (h.diagram.map_bound_l oj)).1
    obtain_dep ⟨a, Y, N, c, R, so⟩ := h.at_l ho
    obtain ⟨ea, ey, eu⟩ := h.root o a Y N c R zero so
    subst a Y N
    have st := (h.stages o κ X U c R so).1
    obtain_dep ⟨r₀, empty₀, rw₀⟩ := hw.1.1
    have rw := z.1.eq_of_empty_l empty₀ empty ▸ rw₀
    have rr := h.fixed_l z oj so.1 (hw.subset_limitOrdinal k st.limit_l r rw)
    have nil {A s} (fs : Fn0_d r A s) : s = r :=
      z.1.eq_of_empty_l (fun p hp => (fs.1 p hp).elim fun i hi => empty i hi.1) empty
    obtain rfl := nil ts.1
    refine (h.mem_iff_l oj rr ee).symm.trans ⟨?_, ?_⟩
    · intro re
      exact ⟨κ, st.ultra.base.top,
        fun s fs _ => (nil fs).symm ▸ re⟩
    · rintro ⟨H, _, pos⟩
      exact pos _ (ts.1.retarget_l fun i _ ix => (empty i (ts.1.bound_l ix).1).elim) ts.2.1
  · intro r rw ih m hm
    exact (sat m).mpr (h.seed_row_next_l Z hw sample zero rw hm ((sat r).mp ih))

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel
