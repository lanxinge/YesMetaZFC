import YesMetaZFC.SetTheory.InnerModel.Recursion.Existence
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 单值部分 Σ₁ 规则的实际序数前缀 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (K : M.Models KPi)
local_alias "kp" => (And.left (KPi.models_iff_l.mp K))
local_alias "I" => kp_pair_l kp
include K

/-- 在每个更早指标已有实际值证书时，一次 Σ₁ 收集产生整个前缀。
    规则只需在已有值处单值，前缀端点的取值存在性留给具体构造。 -/
theorem rc_ord_prefix_l {n} (φ : S1_binary n) (ρ : Env M n)
    (single : ∀ F y z, φ.schema.denote ρ F y → φ.schema.denote ρ F z → y = z)
    {α : M.Domain} (earlier : ∀ i, M.mem i α → ∃ y, Rc_value_d φ ρ i y) :
    ∃ B G, Fn0_d α B G ∧ ∀ i y, Rd_entry_d i y G ↔ M.mem i α ∧ Rc_value_d φ ρ i y := by
  let ψ := rc_value_s φ
  have sat i y : ψ.schema.denote ρ i y ↔ Rc_value_d φ ρ i y := rc_value_sat_l kp.1 ..
  have total i (iα : M.mem i α) := (earlier i iα).imp (fun y hy => (sat i y).mpr hy)
  obtain_dep ⟨B,hB⟩ := KP.s1_collection_l kp ψ ρ α total
  obtain_dep ⟨G,fn,edge⟩ := s1_function_l kp ψ ρ α B total
    (fun i _ y z hy hz => rc_value_unique_l K φ ρ single ((sat i y).mp hy) ((sat i z).mp hz)) (by
      intro i iα y hy
      obtain_dep ⟨z,zB,w,_,hw⟩ := hB i iα
      have hz := (sat i z).mp ((ψ.sat_l ρ i z).mpr ⟨w,hw⟩)
      exact rc_value_unique_l K φ ρ single hz ((sat i y).mp hy) ▸ zB)
  exact ⟨B,G,fn,fun i y => (edge i y).trans (and_congr_right fun _ => sat i y)⟩

/-- 给定同一规则的原值图。每个旧点的规则输入就是原图在该点的限制。 -/
theorem rc_ord_prefix_steps_l {n} (φ : S1_binary n) (ρ : Env M n)
    (single : ∀ F y z, φ.schema.denote ρ F y → φ.schema.denote ρ F z → y = z)
    {α G : M.Domain} (ord : M.IsOrdinal α)
    (values : ∀ i y, Rd_entry_d i y G ↔ M.mem i α ∧ Rc_value_d φ ρ i y) :
    ∀ i, M.mem i α → ∀ y, Rd_entry_d i y G → ∃ R, M.IsRestrictionOf I R G i ∧ φ.schema.denote ρ R y := by
  intro i iα y iy
  obtain_dep ⟨R,rel,step,read⟩ := rc_value_equation_l K φ ρ single ((values i y).mp iy).2
  exact ⟨R,⟨rel,fun j z => (read j z).trans ⟨fun ⟨ji,h⟩ =>
    ⟨ji,(values j z).mpr ⟨ord.transitive i iα j ji,h⟩⟩,fun ⟨ji,jz⟩ => ⟨ji,((values j z).mp jz).2⟩⟩⟩,step⟩

/-- 新端点只需在已经形成的真实前缀上有一个值。用同一组旧规则证书和新值装配其递归证书。 -/
theorem rc_ord_append_l {n} (φ : S1_binary n) (ρ : Env M n)
    (single : ∀ F y z, φ.schema.denote ρ F y → φ.schema.denote ρ F z → y = z)
    {α B G y : M.Domain} (ord : M.IsOrdinal α) (fn : Fn0_d α B G)
    (values : ∀ i z, Rd_entry_d i z G ↔ M.mem i α ∧ Rc_value_d φ ρ i z) (step : φ.schema.denote ρ G y) :
    Rc_value_d φ ρ α y := by
  obtain_dep ⟨s,os,sα⟩ := KP.ordinal_successor_l kp ord
  have ff := fn0_function_l kp fn
  obtain_dep ⟨H,seq,edge⟩ := (show M.IsSequenceOfLength I G α from ⟨ord,ff.1,ff.2.1⟩).exists_append kp I os sα
    (value := y)
  obtain_dep ⟨D,ran⟩ := rd_fun_exists_l kp .range H H H
  have hD : M.IsRangeOf I D H := ran
  have hf : Fn0_d s D H := fn0_of_function_l kp ⟨seq.2.1,seq.2.2,fun i hi => by
    obtain_dep ⟨v,iv⟩ := (seq.2.2 i).mp hi
    exact ⟨v,(hD v).mpr ⟨i,iv⟩,iv⟩⟩
  have old i (iα : M.mem i α) a b (ai : M.mem a i) : Rd_entry_d a b G ↔ Rd_entry_d a b H := by
    have na : a ≠ α := fun e => KP.mem_irrefl_d kp α (ord.transitive i iα α (e ▸ ai))
    exact ⟨fun h => (edge a b).mpr (.inl h),fun h => ((edge a b).mp h).resolve_right (fun e => na e.1)⟩
  have hs i (is : M.mem i s) z (iz : Rd_entry_d i z H) :
      ∃ R, M.IsRestrictionOf I R H i ∧ φ.schema.denote ρ R z := by
    rcases (sα i).mp is with iα | same
    · have iz₀ := ((edge i z).mp iz).resolve_right (fun e => KP.mem_irrefl_d kp α (e.1 ▸ iα))
      obtain_dep ⟨R,restr,h⟩ := rc_ord_prefix_steps_l K φ ρ single ord values i iα z iz₀
      exact ⟨R,⟨restr.1,fun a b => (restr.2 a b).trans (and_congr_right fun ai => old i iα a b ai)⟩,h⟩
    · have e := kp.1.eq_of_same_members i α same
      subst i
      have zy := (((edge α z).mp iz).resolve_left (fun h => KP.mem_irrefl_d kp α ((fn.bound_l h).1))).2
      subst z
      refine ⟨G,⟨ff.1.1,fun a b => ?_⟩,step⟩
      exact ⟨fun h => ⟨(fn.bound_l h).1,(edge a b).mpr (.inl h)⟩,
        fun ⟨aα,h⟩ => ((edge a b).mp h).resolve_right (fun e => KP.mem_irrefl_d kp α (e.1 ▸ aα))⟩
  obtain_dep ⟨T,cert⟩ := rc_cert_cover_l K φ ρ os.transitive hf hs
  exact_pack ⟨T,s,H,cert,sα.predecessor_mem,(edge α y).mpr (.inr ⟨rfl,rfl⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
