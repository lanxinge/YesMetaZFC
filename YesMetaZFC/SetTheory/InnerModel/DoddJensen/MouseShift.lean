import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCompression
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrigin
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrder

/-! # 短迭代中的生成参数

当长比较像只是目标的真初段时，把该初段和参数一起压短。Σ₁ 初等性
反射初段，再把图限制到初段。临界点仍在子层中，故初段本身可迭代。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theorem Dj_origin_d.exists_l {ω b Y V γ ρ q : M.Domain} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k b Y V) (sub : M.MemberSubset V Y) (bg : M.mem γ b)
    (step : M.SuccessorOf ρ γ) (qy : M.mem q Y) (fin : Finite_d I ω q)
    (ord : ∀ x, M.mem x q → M.IsOrdinal x) :
    ∃ s, Dj_mouse_code_d k ω s ∧ Dj_origin_d k ω b Y V ρ q s := by
  have st := it.stage_l Z
  obtain_dep ⟨c, R, m⟩ := spred_exists_l I Z ⟨b, st.index⟩ sub
  have sy : Dj_stage_model_d I Y V c V R := ⟨⟨fun x hx => ⟨sub x hx, hx⟩, fun _ _ hx => hx⟩, m⟩
  obtain_dep ⟨a, X, U, j, σ, p, d, S, sg, mouse, gen, sx, f, ab, pq, fix⟩ :=
    it.mouse_core_l Z hw st sy bg qy fin ord
  obtain rfl := step.eq Z.1 sg
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k a X U
  exact ⟨s, ⟨a, X, U, code, mouse⟩, a, X, U, p, j, code, mouse.2.1.stage_l Z,
    mouse.2.2.1, gen, ⟨d, S, c, R, sx.2, m, f⟩, ab, pq, fix⟩

/-- 有限序数参数沿移位取原像，有限性使用实际坍塌图。 -/
theorem Spred_s1_emb_d.parameter_l {ω X A Y B j p q : M.Domain} (hw : M.IsOmega ω)
    (hx : M.TransitiveSet X) (emb : Spred_s1_emb_d I X A Y B j) (pq : Rd_entry_d p q j)
    (fin : Finite_d I ω q) (ord : ∀ i, M.mem i q → M.IsOrdinal i) :
    Finite_d I ω p ∧ ∀ i, M.mem i p → M.IsOrdinal i := by
  obtain_dep ⟨_, _, _, _, sx, sy, h⟩ := emb
  obtain_dep ⟨_, _, _, iso, inv⟩ := (h.s0_l I).range_collapse_l Z sx sy
  obtain ⟨fp, op, _⟩ := iso.ordinal_parameter_l Z hw hx ((inv p q).mpr pq) fin ord
  exact ⟨fp, op⟩

theorem Dj_shift_d.elementary_l {γ a X U b Y V f : M.Domain}
    (x : Dj_stage_d a X U) (y : Dj_stage_d b Y V)
    (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (h : Dj_shift_d Z γ a X U b Y V f) : Spred_s1_emb_d I X U Y V f := by
  obtain_dep ⟨c, R, sx⟩ := spred_exists_l I Z ⟨a, x.index⟩ ux
  obtain_dep ⟨d, S, sy⟩ := spred_exists_l I Z ⟨b, y.index⟩ vy
  exact ⟨c, R, d, S, sx, sy, ((ra_fin_map_iff_l k).mp h.1).sigma1_l Z x.level y.level h.2.1 sx sy⟩

/-- 在高层的比较像中读到一个初段及其参数，也能在低层同时读到二者。
    真初段本身是目标的元素，因而可和参数合成一个有序对。 -/
theorem Dj_shift_d.initial_l {γ a X U b Y V f B W q z w : M.Domain}
    (x : Dj_stage_d a X U) (y : Dj_stage_d b Y V)
    (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (h : Dj_shift_d Z γ a X U b Y V f) (init : Dj_initial_d B W Y V)
    (bb : M.mem b B) (qb : M.mem q B) (pair : KPair_d M z B q) (wz : Rd_entry_d w z f) :
    ∃ A P g p, Dj_initial_d A P X U ∧ M.mem a A ∧ M.mem p A ∧
      Spred_s1_emb_d I A P B W g ∧ Rd_entry_d a b g ∧ Rd_entry_d p q g ∧
      ∀ i, M.mem i γ → Rd_entry_d i i g := by
  obtain_dep ⟨c, R, d, S, sx, sy, e⟩ := h.elementary_l Z x y ux vy
  obtain_dep ⟨α, oa, lx⟩ := x.level
  obtain_dep ⟨β, ob, ly⟩ := y.level
  have tx := ja_value_trans_l K₀ lx
  have ty := ja_value_trans_l K₀ ly
  have m := e.s0_l I
  obtain_dep ⟨A, p, ab, pq, _⟩ := m.kpair_preimage_l k sx sy tx ty wz pair
  obtain_dep ⟨ν, _, on', _, _, lb, _, cw⟩ := init
  obtain_dep ⟨μ, om, la⟩ := (e.level_iff_l Z sx sy oa lx ob ly ab).mpr ⟨ν, on', lb⟩
  have ax := e.inject.1.input_mem_of_pairMember ab
  have ma := ra_level_lt_l K₀ oa om lx la ax
  have aa := (m.mem_l k sx sy h.2.2.1 ab).mpr bb
  have pa := (m.mem_l k sx sy pq ab).mpr qb
  obtain_dep ⟨P, cp⟩ := ra_cut_exists_l k U A
  obtain_dep ⟨Q, _, pw⟩ := e.inject.1.2.2 P ((ja_value_closed_l K₀ oa lx).2 A ax P cp)
  obtain rfl := ra_cut_unique_l Z.1 cw ((m.cut_l I k sx sy tx ty ab pw).mp cp)
  obtain_dep ⟨l, G, sa⟩ := spred_exists_l I Z ⟨a, aa⟩ (fun t ht => (cp.1 t ht).1)
  obtain_dep ⟨r, T, sb⟩ := spred_exists_l I Z ⟨b, bb⟩ (fun t ht => (cw.1 t ht).1)
  have ta := ja_value_trans_l K₀ la
  obtain_dep ⟨g, eg, res⟩ := m.restrict_l Z sx sy tx ty ab pw sa sb ta (ja_value_trans_l K₀ lb)
  refine ⟨A, P, g, p, ⟨μ, α, om, oa, oa.transitive μ ma, la, lx, cp⟩, aa, pa,
    ⟨l, G, r, T, sa, sb, eg⟩, (res.2 a b).mpr ⟨aa, h.2.2.1⟩, (res.2 p q).mpr ⟨pa, pq⟩, ?_⟩
  exact fun i hi => (res.2 i i).mpr ⟨ta a aa i (h.2.2.2.1 i hi), h.2.2.2.2.2 i hi⟩

/-- 回拉后的参数在可迭代源层内生成一只鼠模型。复合到原目标后由壳的唯一性认回 s。 -/
theorem Dj_origin_d.pull_l {ω γ ρ a X U b Y V f p q s : M.Domain}
    (hw : M.IsOmega ω) (it : Dj_iterable_d k a X U) (sub : M.MemberSubset U X)
    (st : Dj_stage_d b Y V) (gen : Dj_origin_d k ω b Y V ρ q s)
    (step : M.SuccessorOf ρ γ) (fin : Finite_d I ω q) (ord : ∀ i, M.mem i q → M.IsOrdinal i)
    (emb : Spred_s1_emb_d I X U Y V f) (ab : Rd_entry_d a b f) (pq : Rd_entry_d p q f)
    (fix : ∀ i, M.mem i ρ → Rd_entry_d i i f) :
    M.mem γ a ∧ M.mem p X ∧ Finite_d I ω p ∧ (∀ i, M.mem i p → M.IsOrdinal i) ∧
      Dj_origin_d k ω a X U ρ p s := by
  obtain_dep ⟨_, _, lx⟩ := (it.stage_l Z).level
  obtain ⟨fp, op⟩ := Spred_s1_emb_d.parameter_l Z hw (ja_value_trans_l K₀ lx) emb pq fin ord
  have low : M.mem γ b := by
    obtain_dep ⟨d, _, _, _, _, _, src, _, m, ⟨_, _, _, _, u, v, j⟩, db, _, same⟩ := gen
    exact ((j.s0_l I).mem_l k u v (same γ step.predecessor_mem) db).mp
      (src.ordinal.transitive ρ m.1 γ step.predecessor_mem)
  have hx : M.mem γ a ∧ M.mem p X := by
    obtain_dep ⟨_, _, _, _, u, v, j⟩ := emb
    exact ⟨((j.s0_l I).mem_l k u v (fix γ step.predecessor_mem) ab).mpr low,
      j.inject.1.input_mem_of_pairMember pq⟩
  obtain_dep ⟨t, _, h⟩ := Dj_origin_d.exists_l Z hw it sub hx.1 step hx.2 fp op
  exact ⟨hx.1, hx.2, fp, op, (h.comp_l Z emb ab pq fix).unique_l Z hw st gen ▸ h⟩

end YesMetaZFC.SetTheory.InnerModel
