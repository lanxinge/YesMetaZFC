import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTightMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseMove
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseWF

/-! # 单测度分支的首个真遗漏

在同一个逆坍塌中，η 以下可构造的低编码全部出现，而真实短鼠恰好
在 S 处截断。选择首个遗漏时按 η 截取，不把生成界误作鼠的临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ τ H V : M.Domain}

/-- S 是实际短鼠在 B 上的迹，s 在鼠序中是首个遗漏。 -/
structure Dj_mouse_hull_d (k : M.Models KP) (ω μ δ κ τ η B j A S s : M.Domain) (Φ : List Lr_formula) :
    Prop extends Dj_lift_d k ω μ δ κ τ η B j A Φ where
  prepared : Dj_prepared_d k ω μ B j
  span : Dj_span_d k ω η S j
  base : M.mem S B
  traceS : ∀ t, M.mem t S ↔ M.mem t B ∧ Dj_short_d k ω η t
  first : Dj_first_d k ω η S s
  missing : ¬ M.mem s B
  moved : ∃ n d X U, Dj_moved_d k ω η s n d X U
  constructible : ∃ z L, (∀ x, ¬ M.mem x z) ∧ Ja_value_d z η L ∧ M.mem L B ∧ M.MemberSubset L A ∧ Ra_height_d η L ∧
    ∀ ⦃u x⦄, M.mem u η → Ra_bounded_d u x → Ja_member_d z x → M.mem x L

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (hd : M.IsHartogsNumber I δ μ) (no : ¬ Im_measurable_d Z) (bad : Dj_failure_d k ω μ τ H)
include hw wm reg hd no bad

/-- 任意有限反射要求和 μ 小的附加参数都可以保留。 -/
theoremₛ Dj_failure_d.mouse_hull_l (extra : M.CardinalLessOrEqual I V μ) (Φ : List Lr_formula) :
    ∃ κ η B j A S s, Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ ∧
      (∀ y, M.mem y H → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y V → ∃ x, Rd_entry_d x y j) := by
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  obtain_dep ⟨Y,U,stage⟩ := bad.stage_l C hw wm reg hd no
  let φ : Lr_formula := ⟨1,dj_move_rules_m .newest,by simp -implicitDefEqProofs⟩
  obtain_dep ⟨κ,η,B,j,A,Q,_,S,P,_,_,g,prep,cover,hit,fail⟩ :=
    bad.missing_hull_l C hw inf wm hd no extra (φ :: Φ)
  let h := g.toDj_lift_d
  have m := g.toLr_map_d
  have ct := bad.cardinal_l Z hw inf.1.1
  let d : D.Domain := ⟨δ,dj_core_ordinal_l Z δ hd.1⟩
  let v : D.Domain := ⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩
  have cd := (dj_core_regular_l C hw (v := d) (ZFC.hartogs_regular_l I C hw inf hd)).isCardinal
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  -- κ+2 严格低于 η，故从遗漏关系得到的生成鼠也是 η 短鼠。
  have le := (m.limit_l Z hw g.image).mpr lim
  obtain_dep ⟨r,or',kr⟩ := KP.ordinal_successor_l k g.limit.1
  obtain_dep ⟨w,_,rw⟩ := KP.ordinal_successor_l k or'
  have we := oc_succ_in_lim_l k le (oc_succ_in_lim_l k le g.above kr) rw
  have sa := h.pool_l C hw (lim.1.transitive δ dt ω wd) rfl ct g.basis g.pool
  have miss : Dj_missing_d k ω κ Q A := Classical.byContradiction fun none =>
    fail fun x cx low => Classical.byContradiction fun out => none ⟨x,cx,low,out⟩
  obtain_dep ⟨t,short,out⟩ := h.short_gap_l C hw wd cd (v := v) g.upper stage kr rw g.square miss sa
  obtain_dep ⟨s,first⟩ := g.span.front.first_l C hw g.height (fun _ p => p)
    ⟨t,short.mono_l (g.height.transitive w we),out⟩
  have trace x : M.mem x S ↔ M.mem x B ∧ Dj_short_d k ω η x := by
    refine ⟨fun xs => ⟨m.trans S (m.src_l g.pool) x xs,(g.span.front x xs).1⟩,?_⟩
    rintro ⟨xb,hx⟩
    obtain_dep ⟨y,xy⟩ := m.value_l xb
    exact g.span.capture xy hx
  -- 同一壳对空谓词应用低编码完备性，即得式 (2.1)。
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K z η
  have zk := g.limit.1.transitive μ g.lower z (inf.1.1.transitive ω wm z zw)
  have rel : M.IsSetRelationOn I z z :=
    ⟨fun p hp => (zero p hp).elim,fun _ _ ⟨p,_,hp⟩ => (zero p hp).elim⟩
  have core : Dj_core_d k ω z := dj_core_ordinal_l Z z ((hw.isOrdinal k).mem zw)
  have full := h.predicate_complete_l C hw wm reg ct (prep reg) zk (g.fixed z zk) core rel ll
  have absent : ¬ M.mem s B := fun sb => first.2.1 ((trace s).mpr ⟨sb,first.1⟩)
  have moved := (prep reg).finite_move_l C hw m no (show φ ∈ φ :: Φ from List.mem_cons_self ..)
    wm reg le g.span.front first g.image g.pool absent
  have thin := h.restrict_l (Ψ := Φ) (fun _ h => List.mem_cons_of_mem φ h)
  exact ⟨κ,η,B,j,A,S,s,⟨thin,prep reg,g.span,m.src_l g.pool,trace,first,absent,moved,z,L,zero,ll,full⟩,
    cover,hit⟩

end YesMetaZFC.SetTheory.InnerModel
