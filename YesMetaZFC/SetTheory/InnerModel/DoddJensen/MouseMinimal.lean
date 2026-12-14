import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseNoDrop
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseLocal

/-! # 任一生成表示给出的比较数据不早于规范值

先比较层高。层高相同时比较生成界，再沿给定的嵌入比较有限参数。
此处不用要求给定嵌入本身是一条迭代箭头。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ F D X U a ρ p s : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_key_d.origin_l (code : Rd_triple_d s D X U) (m : Dj_mouse1_d k ω D X U)
    (key : Dj_key_d k ω θ F D X U a ρ p) :
    ∃ Y V, Ja_value_d F a Y ∧ Ra_cut_d F Y V ∧ Dj_iterate_d k D X U θ θ Y V ∧
      M.mem ρ θ ∧ M.mem p Y ∧ Dj_origin_d k ω θ Y V ρ p s := by
  obtain_dep ⟨_, _, _, u, α, L, Q, G, R, A, o, f, Y, V, c, S, std, suc, rec', zero,
    leg, st, up, cut, ly⟩ := key
  have h := (dj_history0_iff_l k).mp rec'
  obtain_dep ⟨d, T, root⟩ := h.root_at_l ⟨θ, suc.predecessor_mem⟩ zero
  have sx := h.trace_model_l Z m.2.2.1 root
  have sy := h.trace_model_l Z m.2.2.1 st
  have ff := (h.elementary_l Z).arrows o θ f d X U T c Y V S leg root.2.2.1 st.2.2.1 sx.2 sy.2
  have dt := h.critical o θ f D θ leg root.1 st.1
  have rt := (h.mem_iff_l leg (h.fixed_l Z leg root.1 std.1.1) dt).mp std.1.1
  have od := (m.2.1.stage_l Z).ordinal
  exact ⟨Y, V, ly, cut, h.iterate_l Z st, rt, ff.inject.1.output_mem_of_pairMember up,
    D, X, U, u, f, code, m.2.1.stage_l Z, m.2.2.1, std.1, ⟨d, T, c, S, sx.2, sy.2, ff⟩,
    dt, up, fun x hx => h.fixed_l Z leg root.1 (od.transitive ρ std.1.1 x hx)⟩

include Z in
private theoremₛ op_chain_l {p q r} (oq : ∀ i, M.mem i q → M.IsOrdinal i)
    (or' : ∀ i, M.mem i r → M.IsOrdinal i) (pq : Op_lt_d p q) (qr : Op_lt_d q r) :
    Op_lt_d p r := by
  obtainₛ P, pair := ⟪{q, r}⟫
  obtain_dep ⟨T, tr, pt⟩ := KPi.transitive_cover_l K P
  obtain_dep ⟨δ, od, read⟩ := KP.ordinal_part_l k tr
  have qt := tr P pt q ((pair q).mpr (.inl rfl))
  have rt := tr P pt r ((pair r).mpr (.inr rfl))
  exact pq.trans_l k od (fun i h => (read i).mpr ⟨tr q qt i h, oq i h⟩)
    (fun i h => (read i).mpr ⟨tr r rt i h, or' i h⟩) qr

variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "J" => kp_pair_l l
open Ideal

theoremₛ Dj_origin_d.minimal_l {Y V b σ q v w}
    (hw : M.IsOmega ω) (stage : Dj_compare_stage_d l ω θ F)
    (it : Dj_iterable_d l θ Y V) (ob : M.IsOrdinal b) (ly : Ja_value_d F b Y)
    (cut : Ra_cut_d F Y V) (ord : ∀ i, M.mem i q → M.IsOrdinal i)
    (orig : Dj_origin_d l ω θ Y V σ q s) (vkey : Dj_mouse_key_d l ω θ F s v)
    (tuple : Rd_triple_d w b σ q) : ¬ Dj_tuple_lt_d w v := by
  obtain_dep ⟨D, X, U, code, m, _, a, ρ, p, tag, key⟩ := vkey
  obtain_dep ⟨_, _, _, y, f, code', sx, _, gen, emb, dt, yq, _⟩ := orig
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l code code'
  have card := stage.2.1.isCardinal
  have inf : M.IsInfiniteCardinal J ω θ :=
    ⟨card, ZF.exists_inclusionInjection z J (card.1.transitive ω stage.1)⟩
  obtain_dep ⟨ν, hn⟩ := ZF.exists_hartogsNumber z J θ
  have tn := (hn.2 θ card.1).mpr (ZF.exists_inclusionInjection z J (fun _ h => h))
  have reg := ZFC.hartogs_regular_l J C hw inf hn
  intro lt
  rcases (dj_tuple_lt_read_l tuple tag).mp lt with ba | ⟨rfl, rest⟩
  · exact key.no_initial_l z tn reg m it (fun i hi => (cut.1 i hi).1) emb dt ob ly cut ba
  obtain_dep ⟨u, _, _, _, _, _, _, _, _, _, _, _, _, std, _⟩ := key.2.2.2
  rcases rest with sr | ⟨rfl, qp⟩
  · exact (std.2.1 σ y gen).elim (fun eq => KP.mem_irrefl_d l σ (eq.symm ▸ sr))
      (fun rs => KP.mem_irrefl_d l ρ ((sx.ordinal.mem std.1.1).transitive σ sr ρ rs))
  have no {r} (ur : Rd_entry_d u r f) := key.no_parameter_l z hw tn reg m ly cut emb dt std ur
  obtain_dep ⟨_, _, _, _, src, dst, g⟩ := emb
  obtain_dep ⟨r, _, ur⟩ := g.inject.1.2.2 u std.1.parameter_mem_l
  apply no ur
  rcases std.2.2 y gen with eq | uy
  · have qr := g.inject.1.1.2 y q r yq (eq ▸ ur)
    exact qr ▸ qp
  · obtain_dep ⟨_, _, lx⟩ := sx.level
    have rq := ((g.s0_l J).parameter_order_l l src dst (ja_value_trans_l (ZF.models_kpi_l z) lx)
      (ja_value_trans_l (ZF.models_kpi_l z) ly) ur yq).mp uy
    exact op_chain_l z ord key.2.2.1 rq qp

theoremₛ Dj_origin_d.le_key_l ..
    (hw stage it ob ly cut) (rt : M.mem σ θ) (fin : Finite_d J ω q)
    (ord orig vkey tuple) : v = w ∨ Dj_tuple_lt_d v w := by
  have ow : Dj_key_tuple_d l ω w := ⟨b, σ, q, tuple, ob, stage.2.1.isCardinal.1.mem rt, fin, ord⟩
  rcases dj_tuple_compare_l z hw vkey.tuple_l ow with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (orig.minimal_l C hw stage it ob ly cut ord vkey tuple gt).elim

end YesMetaZFC.SetTheory.InnerModel
