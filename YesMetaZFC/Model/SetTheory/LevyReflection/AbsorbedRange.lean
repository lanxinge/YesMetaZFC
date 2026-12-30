import YesMetaZFC.Model.SetTheory.LevyReflection.Intersection
import YesMetaZFC.SetTheory.Hereditary

/-! # 反射图对遗传小对象及初始序数的固定性 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω j x a b t H D u α N v y δ ξ μ : M.Domain}

variable {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (m : Lr_map_d k ω N j Φ) (wa : M.mem ω α)
    (ca : M.IsCardinal I α)
    (all : ∀ {x y}, Rd_entry_d x y j → Fc_below_d I ω α y →
      ∀ t, M.mem t y → ∃ u, Rd_entry_d u t j)
include Z hw m wa ca all

/-- 值域与 H(α) 的交是传递的。因此每个出现在值域中的遗传小对象
都和它在坍塌里的原像相同。 -/
theoremₛ Lr_map_d.absorbed_l (hh : H_d I α H) (xy : Rd_entry_d x y j) (yh : M.mem y H) : x = y := by
  obtainₛ D,read := ⟪t ∈ H | ∃ u, rd_entry0_sat_l(u,t,j)⟫
  have tr : M.TransitiveSet D := by
    intro b bd v vb
    haveₛ⟨bh,a,ab⟩ := (read _).mp bd
    haveₛ⟨μ,ma,size⟩ := ZF.hmem_size_l I Z ((hh b).mp bh)
    exact (read v).mpr ⟨ZF.h_transitive_l I Z hh _ bh _ vb,all ab (fc_below_l I Z ca.1 wa ma size) v vb⟩
  haveₛ⟨_,fix⟩ := m.fixed_l Z hw tr (fun t td => ((read _).mp td).2)
  exact m.inj_l xy (fix y ((read _).mpr ⟨yh,x,xy⟩))

/-- 以 α 为像的序数恰为该壳在 α 上的初段。 -/
theoremₛ Lr_map_d.absorbed_cut_l (small : Fc_below_d I ω α N)
    (lim : M.IsLimitOrdinal α) (da : Rd_entry_d δ α j) :
    M.IsLimitOrdinal δ ∧ M.mem ω δ ∧ M.mem δ α ∧ ∀ x, M.mem x δ → Rd_entry_d x x j := by
  haveₛ⟨H,hh⟩ := ZF.h_exists_l I Z ca
  haveₛ⟨ξ,xa,init⟩ := m.initial_l Z hw wa ca small all
  have fix x (xd : M.mem x δ) : Rd_entry_d x x j := by
    haveₛ⟨y,xy⟩ := m.value_l (m.trans _ (m.src_l da) _ xd)
    have ya := (m.mem_l Z hw xy da).mp xd
    have eq := m.absorbed_l Z hw wa ca all hh xy (ZF.h_ordinal_l I Z lim hh ya)
    exact eq.symm ▸ xy
  have eq := Z.1.eq_of_same_members δ ξ (fun x => by
    constructor
    · intro xd
      have xx := fix _ xd
      exact (init x).mpr ⟨(m.mem_l Z hw xx da).mp xd,x,xx⟩
    intro hx
    haveₛ⟨low,t,tx⟩ := (init x).mp hx
    have same := m.absorbed_l Z hw wa ca all hh tx (ZF.h_ordinal_l I Z lim hh low)
    exact same ▸ (m.mem_l Z hw tx da).mpr low)
  exact ⟨(m.limit_l Z hw da).mpr lim,(m.mem_l Z hw (m.omega_l Z hw) da).mpr wa,eq.symm ▸ xa,fix⟩

omit wa ca all in
/-- 定义域的原像及容纳值的集合的原像都逐点固定时，函数表的原像
就是原表在较小定义域上的实际限制。 -/
theoremₛ Lr_map_d.fixed_restriction_l {D' H' F F' : M.Domain}
    (dd : Rd_entry_d D' D j) (hh : Rd_entry_d H' H j) (ff : Rd_entry_d F' F j)
    (fix : ∀ i, M.mem i D' → Rd_entry_d i i j) (same : ∀ x, M.mem x H' → Rd_entry_d x x j)
    (fn : Fn0_d D H F) : M.IsRestrictionOf I F' F D' := by
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := m.delta_l Z hw φ c d
  have low : Fn0_d D' H' F' := by
    transferₛ from fn via delta using [dd,hh,ff,fn0_delta_l] reading fn0_sat_l
  have up {x y} (xy : Rd_entry_d x y F') : Rd_entry_d x y F :=
    (m.entry_l Z hw (fix _ (low.bound_l xy).1) (same _ (low.bound_l xy).2) ff).mp xy
  refine ⟨(fn0_function_l k low).1.1,?_⟩
  intro x y
  refine ⟨fun h => ⟨(low.bound_l h).1,up h⟩,?_⟩
  rintro ⟨xd,xy⟩
  haveₛ⟨b,_,xb⟩ := low.2.1 x xd
  exact (fn0_function_l k fn).1.2 x b y (up xb) xy ▸ xb

end YesMetaZFC.SetTheory
