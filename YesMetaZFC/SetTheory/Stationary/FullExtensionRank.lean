import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.SetTheory.Stationary.FullRankTableHeight
import YesMetaZFC.SetTheory.Stationary.FullOrdinalCanonical
import YesMetaZFC.SetTheory.Stationary.FullHeight
import YesMetaZFC.SetTheory.Collapse.RelationSequence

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

def Fe_rank_value_d (F T q B β : E.Domain) : Prop := ∃ f g h c,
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
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local notation "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
local notation "NI" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)))

include hω limit rank carrier order generic in
theorem fe_ordinal_bounded_l {β f : M.Domain} (hβ : M.mem β m) (code : Fo_code_d Z β f) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ Fe_bounded_d Z V r ∧
      Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic r) := by
  obtain ⟨r,eq,_,power,copy⟩ := fo_code_ordinal_l hZFC hω limit rank carrier order generic hβ code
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
  obtain ⟨f,g,h,c,fb,fg,yh,gc,hc⟩ := value
  obtain ⟨r,hr,rfl⟩ := (quot.representatives f).mp (quot.function.bound_l fb).1
  obtain ⟨β,t,edge,rfl,rfl⟩ := (image_entries_l e full ordFn.1.1 y h).mp yh
  obtain ⟨hβ,code⟩ := (ordRead β t).mp edge
  obtain ⟨o,ho,bo,copy⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ code
  obtain ⟨s,_,_,hs,rs,fs,rks⟩ := ft_rank_table_rep_l hZFC hω rank carrier order generic rankFn rankRead r hr.1 hr.2
  have bs : Fe_bounded_d Z V s := ⟨hs,fs.mono_target_l (ZF.v_ordinal_subset_l I Z rank)⟩
  have fnE := (fe_fn_image_l Z.1 hE.1 e inj full V V F).mp rankFn
  have rsE := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 r.graph s.graph F).mp rs
  have eg := (fn0_function_l (ZF.modelsKP hE) fnE).1.2 (e r.graph) g (e s.graph) fg rsE
  subst g
  have oc : Rd_entry_d (e o.graph) c q := ho.symm ▸ hc
  have eq := (ft_class_eq_l Z order generic s o).mpr ((quot.equality s o c c bs bo gc oc).mp rfl)
  exact ⟨r,hr,fb,β,ft_class_l Z order generic o,hβ,rfl,copy,eq ▸ rks⟩

theorem fe_rank_value_unique_l {B x y : E.Domain}
    (hx : Fe_rank_value_d (e F) (e T) q B x) (hy : Fe_rank_value_d (e F) (e T) q B y) : x = y := by
  obtain ⟨r,hr,rd,α,p,_,ex,cp,rp⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hx
  obtain ⟨s,hs,sd,β,t,_,ey,ct,st⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hy
  have eq := (ft_class_eq_l Z order generic r s).mpr ((quot.equality r s B B hr hs rd sd).mp rfl)
  have pt := rk_unique_l NI NZ.1 rp (eq.symm ▸ st)
  have ab := ft_ordinal_injective_l hZFC hω rank carrier order generic cp (pt.symm ▸ ct)
  exact ex.symm.trans ((congrArg e ab).trans ey)

theorem fe_rank_value_total_l (above : M.mem ω m) (regular : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (cofinal : Ft_jonsson_d I ω m)
    {B : E.Domain} (hB : E.mem B C) :
    ∃ y, E.mem y (e m) ∧ Fe_rank_value_d (e F) (e T) q B y := by
  obtain ⟨x,xb⟩ := (quot.range B).mp hB
  obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp (quot.function.bound_l xb).1
  obtain ⟨s,_,β,_,_,hs,rs,fs,_,_,_,hβ,copy⟩ :=
    ft_rank_table_height_l hZFC hω rank carrier order generic above regular strong cofinal rankFn rankRead r hr.1 hr.2
  obtain ⟨t,_,bt⟩ := ordFn.2.2 β hβ
  have code := ((ordRead β t).mp bt).2
  obtain ⟨o,ho,bo,copyo⟩ := fe_ordinal_bounded_l hZFC hω limit rank carrier order generic hβ code
  have bs : Fe_bounded_d Z V s := ⟨hs,fs.mono_target_l (ZF.v_ordinal_subset_l I Z rank)⟩
  obtain ⟨c,_,sc⟩ := quot.function.2.1 (e s.graph) ((quot.representatives _).mpr ⟨s,bs,rfl⟩)
  obtain ⟨d,_,od⟩ := quot.function.2.1 (e o.graph) ((quot.representatives _).mpr ⟨o,bo,rfl⟩)
  have eq := ft_ordinal_unique_l hZFC hω rank carrier order generic copy copyo
  have cd := (quot.equality s o c d bs bo sc od).mpr ((ft_class_eq_l Z order generic s o).mp eq)
  have oc : Rd_entry_d (e t) c q := ho ▸ cd.symm ▸ od
  exact ⟨e β,(image_member_l e inj full).mpr hβ,e r.graph,e s.graph,e t,c,xb,
    (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 r.graph s.graph F).mp rs,
    (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1 β t T).mp bt,sc,oc⟩

theorem fe_rank_value_decrease_l {B D x y : E.Domain} (bd : Rd_entry_d B D L)
    (hx : Fe_rank_value_d (e F) (e T) q B x) (hy : Fe_rank_value_d (e F) (e T) q D y) : E.mem x y := by
  obtain ⟨r,hr,rb,α,p,_,ex,cp,rp⟩ :=
    fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full quot rankFn rankRead ordFn ordRead hx
  obtain ⟨s,hs,sd,β,t,_,ey,ct,st⟩ :=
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
  obtain ⟨K,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote hE (kp_pair_l (ZF.modelsKP hE)) φ ρ
    (source := C) (target := e m)
    (fun B hB => by
      obtain ⟨y,_,val⟩ := fe_rank_value_total_l hZFC hω limit rank carrier order generic hE e inj full
        quot rankFn rankRead ordFn ordRead above regular strong cofinal hB
      exact ⟨y,(sat B y).mpr val⟩)
    (fun B _ x y hx hy => fe_rank_value_unique_l hZFC hω limit rank carrier order generic hE e inj full
      quot rankFn rankRead ordFn ordRead ((sat B x).mp hx) ((sat B y).mp hy))
    (fun B y _ hy => by
      obtain ⟨_,_,_,β,_,hβ,eq,_,_⟩ := fe_rank_value_sound_l hZFC hω limit rank carrier order generic hE e inj full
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
  obtain ⟨K,fn,_,decrease⟩ := fe_rank_function_l hZFC hω limit rank carrier order generic hE e inj full
    quot rankFn rankRead ordFn ordRead above regular strong cofinal
  obtain ⟨S,wf,read⟩ := wf_membership_l hE (e m)
  exact wf_of_map_l hE wf fn (fun B D x y bd bx dy =>
    (read x y).mpr ⟨(fn.bound_l bx).2,(fn.bound_l dy).2,decrease B D x y bd bx dy⟩)

end YesMetaZFC.SetTheory.Stationary
