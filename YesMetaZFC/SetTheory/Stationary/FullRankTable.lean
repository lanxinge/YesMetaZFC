import YesMetaZFC.SetTheory.Stationary.FullHeightBound
import YesMetaZFC.SetTheory.Stationary.FullTowerLos
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 原始秩片段代表的实际地面秩编译表

对每个真实条件上的 V_m 值图逐点取内部秩，所得图仍属于 V_m。定义域由原
函数图唯一确定；非函数输入返回实际空集。因此全部编译值由唯一式集合化为
一张 V_m→V_m 图，不借宿主函数选择，也不输入任何秩 oracle。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule st_relation := Formula.satisfies_isRelation_iff
set_predicate_rule st_rank := rk_sat_l

set_predicate Ft_rank_graph_d / ft_rank_graph_m (A f g) in M using I :=
  ⟪st_relation(g) ∧ ∀ z α, st_pair_mem(z, α, g) ↔ z ∈ A ∧ ∃ x, st_pair_mem(z, x, f) ∧ st_rank(x, α)⟫

theorem Ft_rank_graph_d.unique_l (hE : Extensional M) {A f g h : M.Domain}
    (hg : Ft_rank_graph_d I A f g) (hh : Ft_rank_graph_d I A f h) : g = h :=
  hg.1.eq_of_pairMember_iff hE hh.1 (fun z α => (hg.2 z α).trans (hh.2 z α).symm)

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Ft_rank_source_d / ft_rank_source_m (V P f) in M :=
  ⟪∃ A, A ∈ P ∧ st_fn0(A, V, f)⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 原函数的每个值取得唯一真实秩，实际收集为同定义域的 m 值图。 -/
theorem ft_rank_graph_exists_l {m V A f : M.Domain} (rank : V_d I m V) (fn : Fn0_d A V f) :
    ∃ g, Fn0_d A m g ∧ Ft_rank_graph_d I A f g := by
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => V⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rk_m (𝒞 := kpair_convention_l) .newest (.bound 1))) }
  have read z α : φ.denote ρ z α ↔ ∃ x, Rd_entry_d z x f ∧ Rk_d I x α := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, rk_sat_l I hZF.1]
    rfl
  obtain_dep ⟨g, hg, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (fun z hz => by
      obtain_dep ⟨x, _, hzx⟩ := fn.2.1 z hz
      obtain ⟨α, hα⟩ := ZF.rk_exists_l I hZF x
      exact ⟨α, (read z α).mpr ⟨x, hzx, hα⟩⟩)
    (fun z _ α β hα hβ => by
      obtain_dep ⟨x, hzx, rankx⟩ := (read z α).mp hα
      obtain_dep ⟨y, hzy, ranky⟩ := (read z β).mp hβ
      have eq := (fn0_function_l (ZF.modelsKP hZF) fn).1.2 z y x hzy hzx
      exact rk_unique_l I hZF.1 rankx (eq ▸ ranky))
    (fun z α _ hα => by
      obtain_dep ⟨x, hzx, rankx⟩ := (read z α).mp hα
      exact (ZF.rk_mem_l I hZF rankx rank).mp (fn.bound_l hzx).2)
  exact ⟨g, fn0_of_function_l (ZF.modelsKP hZF) hg, hg.1.1,
    fun z α => (graph z α).trans (and_congr_right fun _ => read z α)⟩

/-- 精确秩图规格本身恢复同定义域的实际 m 值函数性。 -/
theorem Ft_rank_graph_d.function_l {m V A f g : M.Domain} (rank : V_d I m V)
    (fn : Fn0_d A V f) (graph : Ft_rank_graph_d I A f g) : Fn0_d A m g := by
  obtain_dep ⟨h, hh, graphh⟩ := ft_rank_graph_exists_l hZF rank fn
  exact graphh.unique_l I hZF.1 graph ▸ hh

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ft_rank_next_d / ft_rank_next_m (V P f g) in M using I :=
  ⟪(∃ A, A ∈ P ∧ st_fn0(A, V, f) ∧ Ft_rank_graph_d(A, f, g)) ∨ (¬ Ft_rank_source_d(V, P, f) ∧ st_empty(g))⟫

theorem Ft_rank_next_d.unique_l (hE : Extensional M) {V P f g h : M.Domain}
    (hg : Ft_rank_next_d I V P f g) (hh : Ft_rank_next_d I V P f h) : g = h := by
  rcases hg with ⟨A, hAP, fnA, graphg⟩ | ⟨badg, emptyg⟩ <;>
    rcases hh with ⟨B, hBP, fnB, graphh⟩ | ⟨badh, emptyh⟩
  · have eq := fnA.domain_eq_l hE fnB
    subst B
    exact graphg.unique_l I hE graphh
  · exact (badh ⟨A, hAP, fnA⟩).elim
  · exact (badg ⟨B, hBP, fnB⟩).elim
  · exact hE.eq_of_same_members g h (fun x => iff_of_false (emptyg x) (emptyh x))

/-- 编译表在已知合法源图上的读值保留原定义域。 -/
theorem Ft_rank_next_d.graph_l (hE : Extensional M) {V P A f g : M.Domain}
    (next : Ft_rank_next_d I V P f g) (hA : M.mem A P) (fn : Fn0_d A V f) : Ft_rank_graph_d I A f g := by
  rcases next with ⟨B, _, fnB, graph⟩ | ⟨bad, _⟩
  · exact fnB.domain_eq_l hE fn ▸ graph
  · exact (bad ⟨A, hA, fn⟩).elim

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem ft_rank_graph_mem_l {ω m V P A f : M.Domain} (hω : M.IsOmega ω) (above : M.mem ω m)
    (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (rank : V_d I m V) (carrier : Ft_carrier_d I ω V P)
    (hAP : M.mem A P) (fn : Fn0_d A V f) :
    ∃ g, M.mem g V ∧ Fn0_d A m g ∧ Ft_rank_graph_d I A f g := by
  obtain_dep ⟨g, hg, graph⟩ := ft_rank_graph_exists_l Z rank fn
  have hAV := ((carrier A).mp hAP).1
  obtain_dep ⟨μ, hμ, small⟩ := ZFC.inaccessible_member_small_l hZFC hω above regular strong rank hAV
  have fnV := hg.mono_target_l (ZF.v_ordinal_subset_l I Z rank)
  obtain_dep ⟨_, _, _, hgv⟩ := ZF.v_small_function_l Z regular hμ small hAV rank (fn0_function_l (ZF.modelsKP Z) fnV)
  exact ⟨g, hgv, hg, graph⟩

/-- 对所有输入同时实际构造唯一编译表，坏输入统一返回真正的空集。 -/
theorem ft_rank_table_exists_l {ω m V P : M.Domain} (hω : M.IsOmega ω) (above : M.mem ω m)
    (regular : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (rank : V_d I m V) (carrier : Ft_carrier_d I ω V P) :
    ∃ T, Fn0_d V V T ∧ ∀ f g, Rd_entry_d f g T ↔ M.mem f V ∧ Ft_rank_next_d I V P f g := by
  classical
  obtain_dep ⟨o, empty, ho⟩ := hω.1.1
  have hoV := (v_transitive_l I rank) ω (ZF.v_ordinal_mem_l I Z rank above) o ho
  let ρ : Env M 2 := ⟨Fin.cases P (fun _ => V), fun _ => o⟩
  let φ : BinarySchema 2 := {
    code := closedₛ ft_rank_next_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read f g : φ.denote ρ f g ↔ Ft_rank_next_d I V P f g := readₛ ft_rank_next_sat_l I Z.1 ..
  have total f : ∃ g, φ.denote ρ f g ∧ M.mem g V := by
    by_cases good : Ft_rank_source_d V P f
    · obtain_dep ⟨A, hA, fn⟩ := good
      obtain_dep ⟨g, hgv, _, graph⟩ := ft_rank_graph_mem_l hZFC hω above regular strong rank carrier hA fn
      exact ⟨g, (read f g).mpr (.inl ⟨A, hA, fn, graph⟩), hgv⟩
    · exact ⟨o, (read f o).mpr (.inr ⟨good, empty⟩), hoV⟩
  have unique f g h (hg : φ.denote ρ f g) (hh : φ.denote ρ f h) : g = h :=
    ((read f g).mp hg).unique_l I Z.1 ((read f h).mp hh)
  obtain_dep ⟨T, table, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source := V) (target := V) (fun f _ => (total f).imp fun g hg => hg.1)
    (fun f _ => unique f) (fun f g _ hg => by
      obtain_dep ⟨h, hh, hhv⟩ := total f
      exact unique f h g hh hg ▸ hhv)
  exact ⟨T, fn0_of_function_l (ZF.modelsKP Z) table,
    fun f g => (graph f g).trans (and_congr_right fun _ => read f g)⟩

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))
include hω rank carrier order generic

/-- 地面逐点秩图经真正 Łoś 得到原始商中的内部秩，无秩正确性假设。 -/
theorem ft_rank_graph_los_l {r s : Ft_rep_m I G} (same : s.condition = r.condition)
    (graph : Ft_rank_graph_d I r.condition r.graph s.graph) :
    Rk_d NI (ft_class_l Z order generic r) (ft_class_l Z order generic s) := by
  let φ : Formula 1 2 := rk_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := rk_m_freeClosed _ _ rfl rfl
  let ψ := source_core_l φ
  let reps : Fin 2 → Ft_rep_m I G := Fin.cases r (Fin.cases s Fin.elim0)
  let η : Env (N) 2 := ⟨fun i => ft_class_l Z order generic (reps i), fun _ => ft_class_l Z order generic r⟩
  have cover : Ft_cover_d Z r.condition reps := by
    refine Fin.cases (ft_le_refl_l r.union) (Fin.cases ?_ (fun i => Fin.elim0 i))
    change Ft_le_d (M := M) r.condition s.condition
    rw [same]
    exact ft_le_refl_l r.union
  have holds : Ft_holds_d Z ψ reps m := by
    refine ⟨r.condition, r.generic, cover, fun z hz => ?_⟩
    obtain_dep ⟨x, hzx⟩ := (r.domain z).mp hz
    obtain ⟨α, hzα⟩ := (s.domain z).mp (same.symm ▸ hz)
    obtain_dep ⟨_, y, hzy, rk⟩ := (graph.2 z α).mp hzα
    have hrk : Rk_d I x α := r.function.2 z y x hzy hzx ▸ rk
    let values : Fin 2 → M.Domain := Fin.cases x (Fin.cases α Fin.elim0)
    let ρ : Env M 2 := ⟨values, fun _ => m⟩
    have truth : Formula.satisfies ρ φ := (rk_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr hrk
    refine ⟨values, ?_, (source_core_sat_l φ ρ).mpr truth⟩
    exact Fin.cases ((r.eval_at_l I Z.1 hz).mpr hzx)
      (Fin.cases ((s.eval_at_l I Z.1 (same.symm ▸ hz)).mpr hzα) (fun i => Fin.elim0 i))
  have moved := (ft_los_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic ψ
    (source_core_closed_l φ closed) reps η (fun _ => rfl) m).mpr holds
  exact (rk_sat_l NI NZ.1 η (.bound 0) (.bound 1)).mp ((source_core_sat_l φ η).mp moved)

/-- 合法泛型代表直接读取实际地面表，产出同支撑的真实内部秩代表。 -/
theorem ft_rank_table_rep_l {T : M.Domain} (table : Fn0_d V V T)
    (read : ∀ f g, Rd_entry_d f g T ↔ M.mem f V ∧ Ft_rank_next_d I V P f g)
    (r : Ft_rep_m I G) (hrV : M.mem r.graph V) (fn : Fn0_d r.condition V r.graph) :
    ∃ s : Ft_rep_m I G, s.condition = r.condition ∧ s.support = r.support ∧
      M.mem s.graph V ∧ Rd_entry_d r.graph s.graph T ∧ Fn0_d s.condition m s.graph ∧
      Rk_d NI (ft_class_l Z order generic r) (ft_class_l Z order generic s) := by
  obtain_dep ⟨g, hgV, edge⟩ := table.2.1 r.graph hrV
  have graph := (((read r.graph g).mp edge).2).graph_l I Z.1
    (generic.proper r.condition r.generic).1 fn
  have fg := graph.function_l Z rank fn
  have funG := fn0_function_l (ZF.modelsKP Z) fg
  let s : Ft_rep_m I G := ⟨r.condition, r.support, r.union, g, funG.1, funG.2.1, r.generic⟩
  exact_pack ⟨s, rfl, rfl, hgV, edge, fg, ft_rank_graph_los_l hZFC hω rank carrier order generic rfl graph⟩

end YesMetaZFC.SetTheory.Stationary
