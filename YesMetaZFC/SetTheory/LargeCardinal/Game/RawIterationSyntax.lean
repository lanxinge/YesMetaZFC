import YesMetaZFC.SetTheory.LargeCardinal.Game.RawCritical
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawRootSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawRequest
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawArchiveSyntax
import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawIterationState
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax

/-! # 每条实际操作的原根临界点证书编码

量化同一操作列中的全部 payload，所属节点由原代码列定位，根图由原
映射列定位。完整相对根切片及其原生高度界同时进入对象语言。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- X₀,R₀,γ₀,D₀,C₀,o,Q,G,E。
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_raw_critical_native_d / tg_raw_critical_m (p:9) in M using I satisfies tg_raw_critical_read_l :=
  ⟪∀ x1 : 5, rd_entry0_sat_l(x1[0] , x1[1] , p[8]) ∧ It_payload_d(x1[1] , x1[2] , x1[3] , x1[4]) → ∃ x2 : 8, rd_entry0_sat_l(x1[0] , x2[0] , p[6]) ∧ Smdl_d(x2[0] , x2[1] , x2[2]) ∧ It_map_d(p[7] , p[5] , x1[0] , x2[4]) ∧ tg_root_slice_sat_l(rowₛ[p[0] , p[1] , p[2] , p[3] , p[4] , x2[1] , x2[2] , x2[3] , x2[4] , x2[5] , x2[6] , x2[7]]) ∧ (∀ x, rd_entry0_sat_l(x, x2[5] , x2[2]) →
    rd_entry0_sat_l(x, x1[2] , x2[2]))⟫

end

@[simp] theorem tg_raw_critical_closed_l {d} (p : Fin 9 → Term d)
    (hp : ∀ i, (p i).freeSupport = []) : (tg_raw_critical_m p).FreeClosed := by
  simp -implicitDefEqProofs [tg_raw_critical_m,Definitional.Formula.FreeClosed,hp]

theorem tg_raw_critical_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (p : Fin 9 → Term d) :
    Formula.satisfies ρ (tg_raw_critical_m p) ↔
      Tg_raw_critical_d I ((p 0).eval ρ) ((p 1).eval ρ) ((p 2).eval ρ) ((p 3).eval ρ)
        ((p 4).eval ρ) ((p 5).eval ρ) ((p 6).eval ρ) ((p 7).eval ρ) ((p 8).eval ρ) := by
  simp (disch := assumption) only [tg_raw_critical_read_l (I := I), Tg_raw_critical_native_d]
  constructor
  · intro h i q κ L F entry payload
    obtain_dep ⟨v,node,model,root,slice,lower⟩ := h (fun j => [i,q,κ,L,F].get j) ⟨entry,payload⟩
    exact_pack ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,node,model,root,slice,lower⟩
  · intro h v hp
    obtain_dep ⟨c,X,R,C,q,γ,V,t,node,model,root,slice,lower⟩ := h (v 0) (v 1) (v 2) (v 3) (v 4) hp.1 hp.2
    exact_pack ⟨(fun i => [c,X,R,C,q,γ,V,t].get i),node,model,root,slice,lower⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原请求的完整一阶编码

二十四项参数依次给定固定原根、当前模型及五项原树框架；四十六项记录
保留原控制程序。根切片和档案中的选定共同图均作为实际对象量化。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- Ω,S₀,X₀,R₀,γ₀,D₀,C₀,A₀,X,R,w,η,C,χ,z,k,D,r,q,o,n,Q,G,Λ。
section
variable (hKP : M.Models KP)

set_predicate Tg_raw_request_native_d / tg_raw_request_m (r:24 v:46) in M using hKP, hKP.1, (kp_pair_l hKP), tg_issued0_m, tg_issued0_closed_l satisfies tg_raw_request_read_l :=
  ⟪tg_context_data_sat_l(r[10] , r[8] , r[9] , r[11] , r[12]) ∧
    rf_record_sat_l(r[8] , r[9] , r[12] , r[17]) ∧ rf_tuple_sat_l(r[8] , r[9] , v, r[17]) ∧
    esp_eq(v[0] , r[10]) ∧ Formula.satisfies_isOmega_iff(r[0]) ∧
    rr_layer_sat_l(r[0] , r[8] , r[9] , r[10] , r[14]) ∧ r[15] ∈ r[0] ∧ esp_pair(r[15] , v[19] , r[14]) ∧
    Formula.satisfies_isSequenceOfLength_iff(r[16] , r[15]) ∧
    tg_raw_archive_links_sat_l(rowₛ[r[16] , r[19] , r[20] , r[21] , r[22] , r[23]]) ∧
    It_map_d(r[22] , r[19] , r[20] , r[18]) ∧ esp_entry(r[1] , v[7] , r[18]) ∧ esp_entry(r[7] , v[6] , r[18]) ∧
    tg_raw_archive_views_sat_l(rowₛ[r[0] ,r[1] ,r[2] ,r[3] ,r[4] ,r[5] ,r[6] ,r[18] ,r[16] ,
      r[8] ,r[9] ,r[13] ,r[10] ,r[12] ,v[4] ,v[1] ,v[2] ,v[3] ,r[14] ,v[20]]) ∧
    rr_ord_sat_l(r[8] , r[9] , r[13]) ∧ esp_entry(r[13] , v[24] , r[9]) ∧
    (∃ γ V t, tg_root_slice_sat_l(rowₛ[r[2] ,r[3] ,r[4] ,r[5] ,r[6] ,r[8] ,r[9] ,r[12] ,r[18] ,γ,V,t]) ∧
      esp_entry(r[10] , V, r[9]) ∧ (∀ x, esp_entry(x, γ, r[9]) → esp_entry(x, v[24] , r[9])))⟫

end

@[simp] theorem tg_raw_request_closed_l {d} (r : Fin 24 → Term d) (v : Fin 46 → Term d)
    (hr : ∀ i, (r i).freeSupport = []) (hv : ∀ i, (v i).freeSupport = []) :
    (tg_raw_request_m r v).FreeClosed := by
  simp -implicitDefEqProofs [hr, hv]

theorem tg_raw_request_sat_l (hKP : M.Models KP) {d} (ρ : Env M d)
    (r : Fin 24 → Term d) (v : Fin 46 → Term d) : Formula.satisfies ρ (tg_raw_request_m r v) ↔
      Tg_raw_request_d (kp_pair_l hKP) ((r 0).eval ρ) ((r 1).eval ρ) ((r 2).eval ρ) ((r 3).eval ρ)
        ((r 4).eval ρ) ((r 5).eval ρ) ((r 6).eval ρ) ((r 7).eval ρ) ((r 8).eval ρ) ((r 9).eval ρ)
        ((r 10).eval ρ) ((r 11).eval ρ) ((r 12).eval ρ) ((r 13).eval ρ) ((r 14).eval ρ)
        ((r 15).eval ρ) ((r 16).eval ρ) ((r 17).eval ρ) ((r 18).eval ρ)
        ⟨(r 19).eval ρ,(r 20).eval ρ,(r 21).eval ρ,(r 22).eval ρ,(r 23).eval ρ⟩
        (fun i => (v i).eval ρ) := by
  rw [tg_raw_request_read_l hKP]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩,
    fun h => ⟨h.context,h.record,h.values,h.omega,h.external_omega,h.numbers,h.finite,h.index,
      h.sequence,h.links,h.origin,h.name,h.alphabet,h.views,h.ordinal,h.below,h.slice⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原迭代六十六项状态的完整对象语言

二十项头部与四十六项控制记录保持原有坐标。原树、实际请求、原对局
和沿根切片保存的临界界均进入同一状态公式，供响应关系及内部递归使用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- 固定参数：ω,c₀,o,X₀,R₀,γ₀,D₀,C₀,S₀,A₀,A。
-- 头部：X,R,w,z,η,C,m,n,T,Q,G,E,Λ,D,χ,c,q,r,k,f。
section
variable (hZF : M.Models ZF)

set_predicate Tg_raw_iteration_native_d / tg_raw_iteration_m (g:11 v:20 a:46) in M using hZF, hZF.1, (ZF.modelsKP hZF), (kp_pair_l (ZF.modelsKP hZF)) satisfies tg_raw_iteration_read_l :=
  ⟪(v[7] ∈ g[0] ∧ KP.succ0_sat_l(v[6] , v[7]) ∧
    it_tree_sat_l(g[0] , g[1] , v[6] , v[8] , v[9] , v[10] , v[11]) ∧
    esp_function(v[12]) ∧
    (∀ i L, rd_entry0_sat_l(i, L, v[12]) ↔
    (∃ p κ F, rd_entry0_sat_l(i, p, v[11]) ∧ It_payload_d(p, κ, L, F))) ∧
    rd_entry0_sat_l(v[7] , v[15] , v[9]) ∧
    Smdl_d(v[15] , v[0] , v[1]) ∧
    rd_entry0_sat_l(g[2] , g[1] , v[9])) ∧ tg_raw_request_sat_l(rowₛ[g[0] , g[8] , g[3] , g[4] , g[5] , g[6] , g[7] , g[9] , v[0] , v[1] , v[2] , v[4] , v[5] , v[14] , v[3] , v[18] , v[13] , v[17] , v[16] , g[2] , v[7] , v[9] , v[10] , v[12]] , a) ∧ Tg_prefix_d(v[18] , g[10] , v[0] , v[1] , v[5] , a[4] , a[3] , a[20] , v[3] , v[16] , v[19]) ∧ tg_raw_critical_sat_l(rowₛ[g[3] , g[4] , g[5] , g[6] , g[7] , g[2] , v[9] , v[10] , v[11]])⟫

end

@[simp] theorem tg_raw_iteration_closed_l {d} (g : Fin 11 → Term d) (v : Fin 20 → Term d)
    (a : Fin 46 → Term d) (hg : ∀ i, (g i).freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = []) :
    (tg_raw_iteration_m g v a).FreeClosed := by
  simp -implicitDefEqProofs [tg_raw_iteration_m,Definitional.Formula.FreeClosed,hg,hv,ha]

theorem tg_raw_iteration_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d)
    (g : Fin 11 → Term d) (v : Fin 20 → Term d) (a : Fin 46 → Term d) :
    Formula.satisfies ρ (tg_raw_iteration_m g v a) ↔
      Tg_raw_iteration_d hZF ((g 0).eval ρ) ((g 1).eval ρ) ((g 2).eval ρ) ((g 3).eval ρ)
        ((g 4).eval ρ) ((g 5).eval ρ) ((g 6).eval ρ) ((g 7).eval ρ) ((g 8).eval ρ)
        ((g 9).eval ρ) ((g 10).eval ρ) (fun i => (v i).eval ρ) (fun i => (a i).eval ρ) := by
  simp (disch := first | assumption | exact hZF.1) only [tg_raw_iteration_read_l, Tg_raw_iteration_native_d]
  exact ⟨fun ⟨⟨a,b,c,d,e,f,g,h⟩,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩,
    fun h => ⟨⟨h.finite,h.successor,h.tree,h.levels_function,h.levels,h.node,h.model,h.root_node⟩,
      h.request,h.play,h.critical⟩⟩

section
variable (hZF : M.Models ZF)

set_predicate Tg_raw_iteration_code_native_d / tg_raw_iteration_code_m (g:11 s) in M using hZF, hZF.1 satisfies tg_raw_iteration_code_read_l :=
  ⟪∃ x2 : 66, rt_tuple_sat_l(x2, s) ∧ tg_raw_iteration_sat_l(g, selectₛ(x2, fun (i : Fin 20) => i.castAdd 46) , selectₛ(x2, fun (i : Fin 46) => Fin.natAdd 20 i))⟫

end

@[simp] theorem tg_raw_iteration_code_closed_l {d} (g : Fin 11 → Term d) (s : Term d)
    (hg : ∀ i, (g i).freeSupport = []) (hs : s.freeSupport = []) :
    (tg_raw_iteration_code_m g s).FreeClosed := by
  simp -implicitDefEqProofs [tg_raw_iteration_code_m,Definitional.Formula.FreeClosed,hg]
  exact rt_tuple_closed_l _ _ (fun _ => rfl) (by simpa using hs)

theorem tg_raw_iteration_code_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d)
    (g : Fin 11 → Term d) (s : Term d) : Formula.satisfies ρ (tg_raw_iteration_code_m g s) ↔
      Tg_raw_iteration_code_d hZF ((g 0).eval ρ) ((g 1).eval ρ) ((g 2).eval ρ) ((g 3).eval ρ)
        ((g 4).eval ρ) ((g 5).eval ρ) ((g 6).eval ρ) ((g 7).eval ρ) ((g 8).eval ρ)
        ((g 9).eval ρ) ((g 10).eval ρ) (s.eval ρ) := by
  simp (disch := first | assumption | exact hZF.1) only [tg_raw_iteration_code_read_l, Tg_raw_iteration_code_native_d, Tg_raw_iteration_code_d]

end YesMetaZFC.SetTheory.LargeCardinal
