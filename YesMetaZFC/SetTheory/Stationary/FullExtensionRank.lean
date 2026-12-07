import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeedSyntax
import YesMetaZFC.SetTheory.Stationary.FullPowerGeneric
import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeed
import YesMetaZFC.SetTheory.Stationary.FullRankTable
import YesMetaZFC.SetTheory.Stationary.FullHeight
import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.SetTheory.Collapse.RelationSequence

section _merged_0_FullOrdinalTable
/-! # 不依赖泛型选择的实际序数代表表

β 的规范代表以完整 P(β) 为定义域，逐点返回真实成员序型。每张代表图都在
V_m 中；唯一性把全部 β<m 的代表收集成同一张地面表，供泛型扩张内 check 读取。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Fo_code_d / fo_code_m (β f) in M using I, hZF.1 :=
  ⟪Formula.satisfies_isRelation_iff(f) ∧ ∀ z α, Formula.satisfies_orderedPairMem_iff(z, α, f) ↔ z ⊆ β ∧ Fo_type_d(z, α)⟫

theorem Fo_code_d.unique_l {β f g : M.Domain} (h : Fo_code_d hZF β f) (k : Fo_code_d hZF β g) : f = g :=
  h.1.eq_of_pairMember_iff hZF.1 k.1 (fun z α => (h.2 z α).trans (k.2 z α).symm)

theorem fo_code_exists_l {β A : M.Domain} (hβ : M.IsOrdinal β) (power : M.IsPowerSetOf A β) :
    ∃ f, M.IsSetFunctionFromTo I f A A ∧ Fo_code_d hZF β f := by
  obtain_dep ⟨_, f, _, fn, graph⟩ := fo_trace_function_l hZF hβ A
  have read z α : M.PairMember I z α f ↔ M.MemberSubset z β ∧ Fo_type_d z α := by
    rw [graph z α]
    constructor
    · rintro ⟨hz, X, cap, type⟩
      have sub := (power z).mp hz
      have self : Sp_inter_d β z z := fun x => ⟨fun hx => ⟨hx, sub x hx⟩, And.left⟩
      exact ⟨sub, cap.unique_l hZF.1 self ▸ type⟩
    · rintro ⟨sub, type⟩
      exact ⟨(power z).mpr sub, z, (fun x => ⟨fun hx => ⟨hx, sub x hx⟩, And.left⟩), type⟩
  have bound z α (edge : M.PairMember I z α f) : M.mem α A := by
    obtain_dep ⟨sub, type⟩ := (read z α).mp edge
    apply (power α).mpr
    rcases type.bound_l hZF hβ sub with eq | lt
    · exact eq.symm ▸ (fun _ h => h)
    · exact hβ.transitive α lt
  exact ⟨f, ⟨fn.1, fn.2.1, fun z hz => (fn.2.2 z hz).imp fun α ha => ⟨bound z α ha.2, ha.2⟩⟩, fn.1.1, read⟩

theorem Fo_code_d.function_l {β A f : M.Domain} (code : Fo_code_d hZF β f)
    (hβ : M.IsOrdinal β) (power : M.IsPowerSetOf A β) : M.IsSetFunctionFromTo I f A A := by
  obtain_dep ⟨g, fn, hc⟩ := fo_code_exists_l hZF hβ power
  exact hc.unique_l hZF code ▸ fn

/-- 规范图落在原极限秩层，无需额外小性或正规测度。 -/
theorem Fo_code_d.rank_l {m V β f : M.Domain} (code : Fo_code_d hZF β f)
    (limit : M.IsLimitOrdinal m) (rank : V_d I m V) (hβ : M.mem β m) : M.mem f V := by
  obtain_dep ⟨A, power⟩ := ZF.exists_powerSet hZF β
  have hAV := v_power_mem_l I rank limit (ZF.v_ordinal_mem_l I hZF rank hβ) power
  have fn := code.function_l hZF (limit.1.mem hβ) power
  exact v_relation_mem_l I rank limit hAV (fn0_of_function_l (ZF.modelsKP hZF) fn).1

/-- 每个 β<m 的规范图同时收集在地模型里，整个表不依赖 G。 -/
theorem fo_table_exists_l {m V : M.Domain} (limit : M.IsLimitOrdinal m) (rank : V_d I m V) :
    ∃ T, M.IsSetFunctionFromTo I T m V ∧ ∀ β f,
      M.PairMember I β f T ↔ M.mem β m ∧ Fo_code_d hZF β f := by
  let φ : BinarySchema 0 := { code := closedₛ fo_code_m (.bound 1) .newest }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => m⟩
  have read β f : φ.denote ρ β f ↔ Fo_code_d hZF β f := readₛ fo_code_sat_l hZF ..
  obtain_dep ⟨T, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := m) (target := V) (fun β hβ => by
      obtain_dep ⟨A, power⟩ := ZF.exists_powerSet hZF β
      obtain_dep ⟨f, _, code⟩ := fo_code_exists_l hZF (limit.1.mem hβ) power
      exact ⟨f, (read β f).mpr code⟩)
    (fun _ _ _ _ h k => ((read _ _).mp h).unique_l hZF ((read _ _).mp k))
    (fun _ _ hβ h => ((read _ _).mp h).rank_l hZF limit rank hβ)
  exact ⟨T, fn, fun β f => (graph β f).trans (and_congr_right fun _ => read β f)⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullOrdinalTable

section _merged_1_FullOrdinalCanonical
/-! # 地面规范序数表的原始商读取

完整 P(β) 条件确实属于泛型，所以给定的地面规范图无需改动就成为合法代表。
其原始商类由已证的逐点序型规格识别为统一的低序数副本。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem fo_code_ordinal_l {ω m V P R β f : M.Domain}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m) (rank : V_d I m V)
    (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (hβ : M.mem β m) (code : Fo_code_d Z β f) : ∃ r : Ft_rep_m I G,
      r.graph = f ∧ r.support = β ∧ M.IsPowerSetOf r.condition β ∧
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r) := by
  obtain_dep ⟨A, power⟩ := ZF.exists_powerSet Z β
  have genericA := ft_power_generic_l hZFC hω limit rank carrier order generic
    (ZF.v_ordinal_mem_l I Z rank hβ) power
  have fn := code.function_l Z (limit.1.mem hβ) power
  let r : Ft_rep_m I G := ⟨A, β, ft_power_union_l power, f, fn.1, fn.2.1, genericA⟩
  refine ⟨r, rfl, rfl, power, ft_ordinal_trace_l hZFC hω rank carrier order generic
    (limit.1.mem hβ) (fun _ h => h) ?_⟩
  intro z α
  change M.PairMember I z α f ↔ M.mem z A ∧ Fo_trace_d β z α
  rw [code.2 z α]
  exact ⟨fun h => ⟨(power z).mpr h.1, (fo_trace_self_l Z.1 h.1).mpr h.2⟩,
    fun h => ⟨(power z).mp h.1, (fo_trace_self_l Z.1 ((power z).mp h.1)).mp h.2⟩⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullOrdinalCanonical

section _merged_2_FullRankTableHeight
/-! # 实际秩编译值的地面序数识别

编译表给出的同支撑秩代表实际取值于 m，故其类属于 J(m)。真实全塔高度定理
再将它识别为唯一低序数副本，供外部扩张中的秩函数下降使用。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel LargeCardinal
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
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))

/-- 从实际表读值得到原始商中的秩，并由实际高度计算识别其地面序数。 -/
theorem ft_rank_table_height_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m)
    {T : M.Domain} (table : Fn0_d V V T)
    (read : ∀ f g, Rd_entry_d f g T ↔ M.mem f V ∧ Ft_rank_next_d I V P f g)
    (r : Ft_rep_m I G) (hrV : M.mem r.graph V) (fn : Fn0_d r.condition V r.graph) :
    ∃ (s : Ft_rep_m I G) (jm : (N).Domain) (β : M.Domain),
      s.condition = r.condition ∧ s.support = r.support ∧ M.mem s.graph V ∧
      Rd_entry_d r.graph s.graph T ∧ Fn0_d s.condition m s.graph ∧
      Rk_d NI (ft_class_l Z order generic r) (ft_class_l Z order generic s) ∧
      Ft_image_d Z order generic m jm ∧ (N).mem (ft_class_l Z order generic s) jm ∧
      M.mem β m ∧ Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic s) := by
  obtain_dep ⟨s, same, support, hV, edge, fs, rk⟩ :=
    ft_rank_table_rep_l hZFC hω rank carrier order generic table read r hrV fn
  obtain_dep ⟨jm, image, member⟩ := ft_representative_member_l Z order generic s
    (fn0_function_l (ZF.modelsKP Z) fs)
  obtain_dep ⟨β, hβ, copy⟩ := ((ft_height_exact_l hZFC hω rank carrier order generic above regular strong cofinal image).2.1
    (ft_class_l Z order generic s)).mp member
  exact_pack ⟨s, jm, β, same, support, hV, edge, fs, rk, image, member, hβ, copy⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_2_FullRankTableHeight

section _merged_3_FullExtensionRank
/-! # 实际集合商的秩函数

编译表给出每张代表图的秩代表，序数表给出每个旧 β<m 的规范代表。两者在
实际商映射下具有相同值，恰表示该元素的秩为 β。这个条件是扩张内的真实
一阶公式，因此可直接集合化为 C→check(m) 的函数图。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

noncomputable def Fe_rank_value_d (F T q B β : E.Domain) : Prop := ∃ f g h c,
  Rd_entry_d f B q ∧ Rd_entry_d f g F ∧ Rd_entry_d β h T ∧ Rd_entry_d g c q ∧ Rd_entry_d h c q

set_predicate fe_rank_value_native_d / fe_rank_value_m (F T q B β) in M satisfies fe_rank_value_native_sat_l :=
  ⟪∃ f g h c,
    rd_entry_sat_l(f, B, q) ∧ rd_entry_sat_l(f, g, F) ∧
    rd_entry_sat_l(β, h, T) ∧ rd_entry_sat_l(g, c, q) ∧ rd_entry_sat_l(h, c, q)⟫

theorem fe_rank_value_sat_l (hE : Extensional E) {d} (ρ : Env E d) (F T q B β : Term d) :
    Formula.satisfies ρ (fe_rank_value_m F T q B β) ↔
      Fe_rank_value_d (F.eval ρ) (T.eval ρ) (q.eval ρ) (B.eval ρ) (β.eval ρ) := by
  simp only [fe_rank_value_m, Fe_rank_value_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, rd_entry_sat_l hE, Definitional.Term.eval_weaken]
  rfl

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local_alias "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))

include hω limit rank carrier order generic in
theorem fe_ordinal_bounded_l {β f : M.Domain} (hβ : M.mem β m) (code : Fo_code_d Z β f) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ Fe_bounded_d Z V r ∧
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r) := by
  obtain_dep ⟨r,eq,_,power,copy⟩ := fo_code_ordinal_l hZFC hω limit rank carrier order generic hβ code
  have hAV := v_power_mem_l I rank limit (ZF.v_ordinal_mem_l I Z rank hβ) power
  have fn := fn0_of_function_l (ZF.modelsKP Z) (code.function_l Z (limit.1.mem hβ) power)
  refine ⟨r,eq,⟨eq.symm ▸ code.rank_l Z limit rank hβ,?_⟩,copy⟩
  exact eq.symm ▸ fn.mono_target_l ((v_transitive_l I rank) r.condition hAV)

variable (hE : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
  (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
  {A q C L : E.Domain} (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L)
  {F T : M.Domain} (rankFn : Fn0_d V V F)
  (rankRead : ∀ f g, Rd_entry_d f g F ↔ M.mem f V ∧ Ft_rank_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) V P f g)
  (ordFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) T m V)
  (ordRead : ∀ β f, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) β f T ↔
    M.mem β m ∧ Fo_code_d (ZFC.models_zf_l hZFC) β f)
include hω limit rank carrier order generic hE inj full quot rankFn rankRead ordFn ordRead

/-- 扩张内的秩图公式只读取旧表，读出的序数确实是原始商中该代表的秩。 -/
theorem fe_rank_value_sound_l {B y : E.Domain} (value : Fe_rank_value_d (e F) (e T) q B y) :
    ∃ r : Ft_rep_m I G, Fe_bounded_d Z V r ∧ Rd_entry_d (e r.graph) B q ∧
      ∃ β p, M.mem β m ∧ e β = y ∧ Ft_ordinal_d hZFC order generic β p ∧
        Rk_d NI (ft_class_l Z order generic r) p := by
  obtain_dep ⟨f,g,h,c,fb,fg,yh,gc,hc⟩ := value
  obtain ⟨r,hr,rfl⟩ := (quot.representatives f).mp (quot.function.bound_l fb).1
  obtain_dep ⟨β,t,edge,rfl,rfl⟩ := (image_entries_l e full ordFn.1.1 y h).mp yh
  obtain ⟨hβ,code⟩ := (ordRead β t).mp edge
  obtain_dep ⟨o,ho,bo,copy⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ code
  obtain_dep ⟨s,_,_,hs,rs,fs,rks⟩ := ft_rank_table_rep_l hZFC hω rank carrier order generic rankFn rankRead r hr.1 hr.2
  have bs : Fe_bounded_d Z V s := ⟨hs,fs.mono_target_l (ZF.v_ordinal_subset_l I Z rank)⟩
  have fnE := (fe_fn_image_l Z.1 hE.1 e inj full V V F).mp rankFn
  have rsE := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 r.graph s.graph F).mp rs
  have eg := (fn0_function_l (ZF.modelsKP hE) fnE).1.2 (e r.graph) g (e s.graph) fg rsE
  subst g
  have oc : Rd_entry_d (e o.graph) c q := ho.symm ▸ hc
  have eq := (ft_class_eq_l Z order generic s o).mpr ((quot.equality s o c c bs bo gc oc).mp rfl)
  exact_pack ⟨r,hr,fb,β,ft_class_l Z order generic o,hβ,rfl,copy,eq ▸ rks⟩

theorem fe_rank_value_unique_l {B x y : E.Domain}
    (hx : Fe_rank_value_d (e F) (e T) q B x) (hy : Fe_rank_value_d (e F) (e T) q B y) : x = y := by
  obtain_dep ⟨r,hr,rd,α,p,_,ex,cp,rp⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hx
  obtain_dep ⟨s,hs,sd,β,t,_,ey,ct,st⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hy
  have eq := (ft_class_eq_l Z order generic r s).mpr ((quot.equality r s B B hr hs rd sd).mp rfl)
  have pt := rk_unique_l NI NZ.1 rp (eq.symm ▸ st)
  have ab := ft_ordinal_injective_l hZFC hω rank carrier order generic cp (pt.symm ▸ ct)
  exact ex.symm.trans ((congrArg e ab).trans ey)

theorem fe_rank_value_total_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m)
    {B : E.Domain} (hB : E.mem B C) :
    ∃ y, E.mem y (e m) ∧ Fe_rank_value_d (e F) (e T) q B y := by
  obtain_dep ⟨x,xb⟩ := (quot.range B).mp hB
  obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xb).1
  obtain_dep ⟨s,_,β,_,_,hs,rs,fs,_,_,_,hβ,copy⟩ :=
    ft_rank_table_height_l hZFC hω rank carrier order generic above regular strong cofinal rankFn rankRead r hr.1 hr.2
  obtain_dep ⟨t,_,bt⟩ := ordFn.2.2 β hβ
  have code := ((ordRead β t).mp bt).2
  obtain_dep ⟨o,ho,bo,copyo⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ code
  have bs : Fe_bounded_d Z V s := ⟨hs,fs.mono_target_l (ZF.v_ordinal_subset_l I Z rank)⟩
  obtain_dep ⟨c,_,sc⟩ := quot.function.2.1 (e s.graph) ((quot.representatives _).mpr ⟨s,bs,rfl⟩)
  obtain_dep ⟨d,_,od⟩ := quot.function.2.1 (e o.graph) ((quot.representatives _).mpr ⟨o,bo,rfl⟩)
  have eq := ft_ordinal_unique_l hZFC hω rank carrier order generic copy copyo
  have cd := (quot.equality s o c d bs bo sc od).mpr ((ft_class_eq_l Z order generic s o).mp eq)
  have oc : Rd_entry_d (e t) c q := ho ▸ cd.symm ▸ od
  exact_pack ⟨e β,(image_member_l e inj full).mpr hβ,e r.graph,e s.graph,e t,c,xb,
    (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 r.graph s.graph F).mp rs,
    (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 β t T).mp bt,sc,oc⟩

theorem fe_rank_value_decrease_l {B D x y : E.Domain} (bd : Rd_entry_d B D L)
    (hx : Fe_rank_value_d (e F) (e T) q B x) (hy : Fe_rank_value_d (e F) (e T) q D y) : E.mem x y := by
  obtain_dep ⟨r,hr,rb,α,p,_,ex,cp,rp⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hx
  obtain_dep ⟨s,hs,sd,β,t,_,ey,ct,st⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hy
  have rs := (quot.membership r s B D hr hs rb sd).mp bd
  have pt := ZF.rk_member_l NI NZ rp st rs
  have ab := (ft_ordinal_member_l hZFC hω rank carrier order generic cp ct).mp pt
  exact ex ▸ ey ▸ (image_member_l e inj full).mpr ab

/-- 实际图上的唯一式替换给出商载体上的真实秩函数。 -/
theorem fe_rank_function_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) : ∃ K,
    Fn0_d C (e m) K ∧
    (∀ B y, Rd_entry_d B y K ↔ E.mem B C ∧ Fe_rank_value_d (e F) (e T) q B y) ∧
    ∀ B D x y, Rd_entry_d B D L → Rd_entry_d B x K → Rd_entry_d D y K → E.mem x y := by
  let ρ : Env E 3 := ⟨Fin.cases q (Fin.cases (e T) (fun _ => e F)),fun _ => C⟩
  let φ : BinarySchema 3 := { code := closedₛ fe_rank_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat B y : φ.denote ρ B y ↔ Fe_rank_value_d (e F) (e T) q B y := readₛ fe_rank_value_sat_l hE.1 ..
  obtain_dep ⟨K,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote hE (kp_pair_l (ZF.modelsKP hE)) φ ρ
    (source := C) (target := e m)
    (fun B hB => by
      obtain_dep ⟨y,_,val⟩ := fe_rank_value_total_l hZFC hω limit rank carrier order generic hE e inj full
        quot rankFn rankRead ordFn ordRead above regular strong cofinal hB
      exact ⟨y,(sat B y).mpr val⟩)
    (fun B _ x y hx hy => fe_rank_value_unique_l hZFC hω limit rank carrier order generic hE e inj full
      quot rankFn rankRead ordFn ordRead ((sat B x).mp hx) ((sat B y).mp hy))
    (fun B y _ hy => by
      obtain_dep ⟨_,_,_,β,_,hβ,eq,_,_⟩ := fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full
        quot rankFn rankRead ordFn ordRead ((sat B y).mp hy)
      exact eq ▸ (image_member_l e inj full).mpr hβ)
  have graph B y : Rd_entry_d B y K ↔ E.mem B C ∧ Fe_rank_value_d (e F) (e T) q B y :=
    (read B y).trans (and_congr_right fun _ => sat B y)
  exact ⟨K,fn0_of_function_l (ZF.modelsKP hE) fn,graph,fun B D x y bd bx dy =>
    fe_rank_value_decrease_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead
      ordFn ordRead bd ((graph B x).mp bx).2 ((graph D y).mp dy).2⟩

/-- 良基性沿真实秩函数回拉；使用的是扩张内基础公理，未假设地模型外部良基。 -/
theorem fe_quotient_wf_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m) : Wf_rel_d C L := by
  obtain_dep ⟨K,fn,_,decrease⟩ := fe_rank_function_l hZFC hω limit rank carrier order generic hE e inj full
    quot rankFn rankRead ordFn ordRead above regular strong cofinal
  obtain_dep ⟨S,wf,read⟩ := wf_membership_l hE (e m)
  exact wf_of_map_l hE wf fn (fun B D x y bd bx dy =>
    (read x y).mpr ⟨(fn.bound_l bx).2,(fn.bound_l dy).2,decrease B D x y bd bx dy⟩)

end YesMetaZFC.SetTheory.Stationary
end _merged_3_FullExtensionRank
