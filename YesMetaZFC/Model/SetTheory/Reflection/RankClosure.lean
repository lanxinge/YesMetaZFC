import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.SetTheory.CumulativeRelativeRead
import YesMetaZFC.SetTheory.CumulativeRank
import YesMetaZFC.SetTheory.Choice

/-! # 序数子集闭包与实际秩层

在传递模型内枚举任意集合。它的外部子集由序数原像重建，故全部相对幂集
都是实际幂集。同一份累积历史于是可以在背景中读取。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF) {U : M.Domain}
  (tr : M.TransitiveSet U) (nU : Nonempty {x // M.mem x U})
local_alias "N" => rt_model_l U nU
include z tr in

private theorem rt_subset_closure_l (C : (N).Models ZFC)
    (closed : ∀ a b, M.mem a U → M.IsOrdinal a → M.MemberSubset b a → M.mem b U)
    (a : (N).Domain) {y : M.Domain} (hy : M.MemberSubset y a.val) : M.mem y U := by
  let zn := ZFC.models_zf_l C
  let kp := ZF.modelsKP z
  obtain_dep ⟨α,f,oa,fn,onto⟩ := ZFC.ordinal_enum_l C (kp_pair_l (ZF.modelsKP zn)) a
  have fn' := (rt_fn_l tr nU z.1 α a f).mp (fn0_of_function_l (ZF.modelsKP zn) fn)
  have entry := rt_entry_l tr nU z.1
  let ρ : Env M 2 := ⟨Fin.cases y (fun _ => f.val),fun _ => a.val⟩
  let φ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
  have read i : φ.denote ρ i ↔ ∃ x, M.mem x y ∧ Rd_entry_d i x f.val := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l z.1]
    rfl
  obtain ⟨B,sep⟩ := ZF.separation_exists_d z φ ρ α.val
  have readB i := (sep i).trans (and_congr_right fun _ => read i)
  let b : (N).Domain := ⟨B,closed α.val B α.property ((rt_ordinal_iff_l tr nU kp α).mp oa) (fun i hi => ((readB i).mp hi).1)⟩
  let σ : Env (N) 2 := ⟨Fin.cases b (fun _ => f),fun _ => a⟩
  let ψ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3)))}
  have image x : ψ.denote σ x ↔ ∃ i, (N).mem i b ∧ Rd_entry_d i x f := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l zn.1]
    rfl
  obtain ⟨v,sv⟩ := ZF.separation_exists_d zn ψ σ a
  have eq := z.1.eq_of_same_members v.val y (fun x => ⟨fun hx => by
    let t : (N).Domain := ⟨x,tr v.val v.property x hx⟩
    obtain_dep ⟨i,hi,ix⟩ := (image t).mp ((sv t).mp hx).2
    obtain_dep ⟨w,hw,iw⟩ := ((readB i.val).mp hi).2
    exact ((fn0_function_l kp fn').1.2 i.val w x iw ((entry i t f).mp ix)) ▸ hw,
    fun hx => by
      let t : (N).Domain := ⟨x,tr a.val a.property x (hy x hx)⟩
      obtain_dep ⟨i,hi,it⟩ := onto t (hy x hx)
      exact (sv t).mpr ⟨hy x hx,(image t).mpr ⟨i,(readB i.val).mpr ⟨hi,x,hx,(entry i t f).mp it⟩,it⟩⟩⟩)
  exact eq ▸ v.property

include tr in
/-- 若一个传递 ZFC 模型包含其各序数的全部子集，则它正是该高度的累积层。 -/
theorem rt_rank_of_ordinal_subsets_l (C : (N).Models ZFC) {δ : M.Domain} (lim : M.IsLimitOrdinal δ)
    (height : ∀ a, M.mem a U ∧ M.IsOrdinal a ↔ M.mem a δ)
    (closed : ∀ a b, M.mem a U → M.IsOrdinal a → M.MemberSubset b a → M.mem b U) :
    V_d (kp_pair_l (ZF.modelsKP z)) δ U := by
  let zn := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP z)
  let J := kp_pair_l (ZF.modelsKP zn)
  have all a b (ha : M.mem a U) (hb : M.MemberSubset b a) : M.mem b U :=
    rt_subset_closure_l z tr nU C closed ⟨a,ha⟩ hb
  have rank (a b : (N).Domain) (h : V_d J a b) : V_d I a.val b.val := by
    let ρ : Env (N) 2 := ⟨Fin.cases b (fun _ => a),fun _ => a⟩
    have cert := (vr_sat_l (ZF.modelsKP z) tr nU ρ (.bound 1) .newest).mp
      ((v_sigma_sat_l (ZF.modelsKP zn) ρ (.bound 1) .newest).mpr h)
    exact cert.absolute_l (ZF.modelsKP z) tr b.property all
  obtain ⟨V,rV⟩ := ZF.v_exists_l I z lim.1
  have eq := z.1.eq_of_same_members V U (fun x => ⟨fun hx => by
    obtain_dep ⟨β,B,βδ,rB,xB⟩ := (ZF.v_limit_mem_l I z rV lim.2.2 x).mp hx
    let a : (N).Domain := ⟨β,((height β).mpr βδ).1⟩
    obtain ⟨b,br⟩ := ZF.v_exists_l J zn (rt_ordinal_l tr nU a (lim.1.mem βδ))
    have eq := ZF.v_unique_l I z rB (rank a b br)
    exact tr b.val b.property x (eq ▸ xB),fun hx => by
      obtain_dep ⟨a,b,br,xb⟩ := ZF.v_cover_l J zn ⟨x,hx⟩
      have aδ := (height a.val).mp ⟨a.property,(rt_ordinal_iff_l tr nU (ZF.modelsKP z) a).mp (v_ordinal_l J br)⟩
      exact (ZF.v_limit_mem_l I z rV lim.2.2 x).mpr ⟨a.val,b.val,aδ,rank a b br,xb⟩⟩)
  exact eq ▸ rV

end YesMetaZFC.SetTheory.Internal
