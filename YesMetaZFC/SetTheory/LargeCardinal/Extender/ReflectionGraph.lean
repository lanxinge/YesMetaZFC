import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionColumn

/-! # 反射图形给出的函数闭点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω d f i x y r δ A n t D u v μ E C s : M.Domain}

/-- 只用两个指定位置记录图的一条边，不使用序数配对。 -/
set_predicate Ek_graph_d / ek_graph_m (δ n i r f A) in M :=
  ⟪∀ t, t ∈ A ↔ Fn0_d(n,δ,t) ∧ ∃ x y, rd_entry0_sat_l(i,x,t) ∧
    rd_entry0_sat_l(r,y,t) ∧ rd_entry0_sat_l(x,y,f)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ ek_graph_l (δ n i r f : M.Domain) : ∃ A, Ek_graph_d δ n i r f A := by
  obtainₛ D,hD := ⟪n ⟶ δ⟫ using I
  obtainₛ A,read := ⟪t ∈ D | ∃ x y, rd_entry0_sat_l(i,x,t) ∧
    rd_entry0_sat_l(r,y,t) ∧ rd_entry0_sat_l(x,y,f)⟫
  exact ⟨A,fun t => (read t).trans (and_congr
    ((hD _).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)⟩

/-- 反射函数图的临界点对原函数封闭。只要求图是单值的，允许部分函数。 -/
theoremₛ Ek_graph_d.closed_l (tower : Ek_tower_d ω δ C)
    (nw : M.mem n ω) (hi : M.mem i n) (hr : M.mem r n) (ne : i ≠ r)
    (graph : Ek_graph_d δ n i r f A) (fn : M.IsSetFunction I f)
    (check : Ek_check_d ω δ C A) :
    ∃ d, M.mem d δ ∧ M.mem ω d ∧ Ra_card_d d C ∧
      ∀ x y, Rd_entry_d x y f → M.mem x d → M.mem y δ → M.mem y d := by
  haveₛ⟨d,dd,wd,card,_,all⟩ := check
  refine ⟨d,dd,wd,card,?_⟩
  intro x y xy xd yd
  haveₛ⟨μ,md,ym,cm,_,E,_,row⟩ := all y yd
  have xm := cm.2.1.transitive _ row.1 _ xd
  haveₛ⟨t,ft,ix,ry⟩ := ep_two_values_l Z ne hi hr xm ym
  have ta := (graph _).mpr ⟨ft.mono_target_l (tower.limit.1.transitive _ md),x,y,ix,ry,xy⟩
  haveₛ⟨s,fs,is',sa⟩ := row.column_l Z tower card wd nw hi xd ft ix ta
  haveₛ⟨_,u,v,iu,rv,uv⟩ := (graph _).mp sa
  obtain rfl := (fn0_function_l k fs).1.2 _ _ _ is' iu
  obtain rfl := fn.2 _ _ _ xy uv
  exact (fs.bound_l rv).2

end YesMetaZFC.SetTheory.LargeCardinal
