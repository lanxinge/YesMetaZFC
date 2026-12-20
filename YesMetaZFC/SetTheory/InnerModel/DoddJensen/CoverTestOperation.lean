import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestValues

/-! # 原始操作的逐点搬运

把全函数在代表上的取值规律写成集合语言。归纳只量化真实的低定义域、
函数图、商点和命中表。每个低极限界的函数族由同一个 Ξ 确定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r Ξ F B G S : M.Domain}

variable (e : Extensional M) in
set_predicate Dj_tracks_d / dj_tracks_m (η X Ξ r F B G S) in M using e :=
  ⟪∀ v ∈ η, Formula.satisfies_isLimitOrdinal_iff(v) → ∀ δ, rd_entry0_sat_l(v,δ,r) → ∀ ξ ∈ δ,
    ∀ f ∈ Ξ, ∀ g ∈ Ξ, Fn0_d(v,X,f) → Fn0_d(v,X,g) →
    ∀ x y, Dj_output_d(F,B,f,ξ,x) → Dj_output_d(F,B,g,ξ,y) →
    (∃ U V, rd_entry0_sat_l(U,V,r) ∧ ξ ∈ V ∧ ∀ i ∈ U, ∀ u w, rd_entry0_sat_l(i,u,f) →
      rd_entry0_sat_l(i,w,g) → rd_entry0_sat_l(u,w,G)) → rd_entry0_sat_l(x,y,S)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {s : Dj_site_m t}

/-- 对任意已实现的共同坐标读取搬运律。 -/
theoremₛ Dj_tracks_d.read_l (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
    {x y : Dj_val_m s} (hit : x.two_d y (fun a b => Rd_entry_d a b G)) : Rd_entry_d x.val y.val S := by
  obtain ⟨fx,fa⟩ := (s.win.pool x.fn).mp x.member
  obtain ⟨gy,ga⟩ := (s.win.pool y.fn).mp y.member
  exact tr s.v s.low s.limit s.δ s.win.move s.ξ s.coord x.fn fa y.fn ga fx gy x.val y.val x.out y.out hit

theoremₛ dj_tracks_l (t : Dj_collapse_m k R η L a X N r Ξ)
    (all : ∀ (s : Dj_site_m t) (x y : Dj_val_m s),
      x.two_d y (fun a b => Rd_entry_d a b G) → Rd_entry_d x.val y.val S) :
    Dj_tracks_d η X Ξ r t.F t.B G S := by
  intro v ve lv δ vd ξ xd f fa g ga fn gn x y fx gy hit
  obtain_dep ⟨d,W,w⟩ := t.family.window ve lv
  obtain rfl := t.family.inject.1.1.2 v δ d vd w.move
  let s : Dj_site_m t := ⟨v,δ,W,ξ,ve,lv,w,xd⟩
  exact all s ⟨f,x,(w.pool _).mpr ⟨fn,fa⟩,fx⟩ ⟨g,y,(w.pool _).mpr ⟨gn,ga⟩,gy⟩ hit

/-- 固定两端参数就得到常值图的交换律。 -/
theoremₛ Dj_tracks_d.constant_l (t : Dj_collapse_m k R η L a X N r Ξ) (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
    (src : M.IsSetFunctionFromTo I G X X) (fn : M.IsSetFunctionFromTo I S t.U t.U) : Ra_comm_d t.g G S := by
  intro p q u v pq pu qv
  obtain_dep ⟨s,_⟩ := t.onto_l Z (fn.output_mem_of_pairMember qv)
  obtain_dep ⟨f,fw,fo,first⟩ := t.constant_l Z s pq
  have ux := src.output_mem_of_pairMember pu
  obtain_dep ⟨z,_,uz⟩ := t.map.inject.1.2.2 u ux
  obtain_dep ⟨g,gw,go,last⟩ := t.constant_l Z s uz
  let x : Dj_val_m s := ⟨f,q,fw,fo⟩
  let y : Dj_val_m s := ⟨g,z,gw,go⟩
  have hit : x.two_d y (fun a b => Rd_entry_d a b G) := by
    refine (s.win.principal_l Z s.coord).mono_l ?_
    intro i iv a b ia ib
    obtain rfl := x.unique_l ia (first i iv)
    obtain rfl := y.unique_l ib (last i iv)
    exact pu
  have eq : z = v := fn.1.2 q z v (tr.read_l Z hit) qv
  exact eq ▸ uz

variable {h : Dj_test_m k ω R η L a X Y N r} {t : Dj_target_m h} {s : Dj_site_m t.toDj_collapse_m}

namespace Dj_val_m
variable (x : Dj_val_m s)

/-- 在每个源坐标上对当前代表应用同级项，产生新代表。 -/
theoremₛ calc_l {p} (px : M.mem p X) :
    ∃ y : Dj_val_m s, ∀ i, M.mem i s.v → ∀ a b, x.at_d i a → y.at_d i b → Ra_tm_d k X h.S p a b := by
  have vx := ((s.win.pool _).mp x.member).2
  obtain_dep ⟨a,ax,read⟩ := h.term_l Z vx
  obtain_dep ⟨q,qx,comp⟩ := (h.base_l Z).comp_l k ax px
  obtain_dep ⟨f,fw,val⟩ := h.realize_l Z s.low s.win.pool qx
  obtain_dep ⟨z,_,fz⟩ := t.total_l Z s fw
  refine ⟨⟨f,z,fw,fz⟩,?_⟩
  intro i iv u v iu iv'
  have b := h.base_l Z
  have fn := h.grade.functions_l.1
  obtain_dep ⟨w,_,out,_⟩ := ra_tm_function_l Z b.trans b.closed fn p px u (x.mem_l iu)
  have eq := (comp (read i u iu) out).unique_l Z b.trans b.closed fn ((val i iv v).mp iv')
  exact eq ▸ out

end Dj_val_m
end YesMetaZFC.SetTheory.InnerModel
