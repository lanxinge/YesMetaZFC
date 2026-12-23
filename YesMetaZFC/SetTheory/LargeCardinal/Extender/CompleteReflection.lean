import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionVisibility
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences

/-! # 反射检验的完整性闭句
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e S d x δ A n t h D w η B s κ K C : M.Domain}

variable (k₀ : M.Models KP) in
/-- 指定反射高度，供已知固定段上的初等转移。 -/
set_predicate Ek_complete_at_d / ek_complete_at_m (δ) in M using k₀,k₀.1 :=
  ⟪∃ ω C, ek_tower_sat_l(ω,δ,C) ∧
    ∀ A, (∀ t ∈ A, Eg_tuple_d(ω,δ,t)) → Ek_check_d(ω,δ,C,A)⟫

variable (k₀ : M.Models KP) in
/-- 向下反射只用闭句，不要求高度有原像。 -/
set_predicate Ek_complete_d / ek_complete_m () bound in M using k₀,k₀.1 :=
  ⟪∃ δ, Ek_complete_at_d(δ)⟫

/-- 在传递集 X 外部检验同一组见证，暂不要求 X 满足任何公理。 -/
structure Ek_total_d (ω δ C X : M.Domain) : Prop where
  tower : Ek_tower_d ω δ C
  index : M.mem δ X
  carrier : M.mem C X
  check : ∀ A, M.mem A X → (∀ t, M.mem t A → Eg_tuple_d ω δ t) → Ek_check_d ω δ C A

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
/-- 用实际的传递包含将每一份内部参数送出，再把通过检验的表拉回。 -/
theoremₛ Ek_total_d.read_l (h : Ek_total_d ω δ C X) (tr : M.TransitiveSet X)
    (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP) :
    Ek_complete_d (M := rt_model_l X ne) := by
  let D := rt_model_l X ne
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := rt_model_full_l tr ne
  let w : D.Domain := ⟨ω,tr _ h.index _ (h.tower.omega_lt_l k)⟩
  let d : D.Domain := ⟨δ,h.index⟩
  let c : D.Domain := ⟨C,h.carrier⟩
  have tower : Ek_tower_d (e w) (e d) (e c) := h.tower
  refine ⟨d,w,c,tower.preimage_l l k e ei full (rt_omega_l tr ne Z.1 w tower.omega),?_⟩
  intro A words
  have pass : Ek_check_d (e w) (e d) (e c) (e A) := by
    apply h.check _ A.property
    intro t ta
    haveₛ⟨s,sa,rfl⟩ := (full A t).mp ta
    change Eg_tuple_d (e w) (e d) (e s)
    transferₛ from (words _ sa) via e using [eg_tuple_delta_l]
  exact pass.preimage_l l Z e ei full tower.omega tower.transitive (tower.closed_l k)

include Z in
/-- 从后继层上移到与之幂集相容的传递扩张。
只需先在旧层收集 δ 上的全部有限序列，再将每个新测试看作它的子集。 -/
theoremₛ Ek_total_d.extend_l (h : Ek_total_d ω δ C X)
    (lim : M.IsLimitOrdinal η) (lx : InnerModel.Ja_value_d B η X)
    (cy : Rd_closed_d Y) (agree : Ra_agree_d κ X Y) : Ek_total_d ω δ C Y := by
  have wx := ja_value_trans_l K lx _ h.index _ (h.tower.omega_lt_l k)
  haveₛ⟨S,sx,space⟩ := ja_fseq_space_l Z h.tower.omega lim lx wx h.index
  refine ⟨h.tower,agree.sub _ h.index,agree.sub _ h.carrier,?_⟩
  intro A ay words
  refine h.check A (agree.subset_l k (ja_value_closed_l K lim.1 lx).1 cy sx ay ?_) words
  intro t ta
  haveₛ⟨n,nw,fn⟩ := words _ ta
  exact (space _).mpr ⟨n,nw,fn0_function_l k fn⟩

variable (CM : M.Models ZFC)
include CM in
/-- 闭句在 ZFC 模型里直接给出 Woodin 基数。 -/
theoremₛ Ek_complete_d.woodin_l (h : Ek_complete_d (M := M)) :
    ∃ δ, Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) δ := by
  haveₛ⟨δ,ω,C,tower,pass⟩ := h
  exact ⟨δ,(tower.woodin_l CM).resolve_left fun ⟨A,words,no⟩ => no (pass A words)⟩

end YesMetaZFC.SetTheory.LargeCardinal
