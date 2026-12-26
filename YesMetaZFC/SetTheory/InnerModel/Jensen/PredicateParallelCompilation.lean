import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockFirstReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelGraph

/-! # 移位函数图的共同内部程序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a b r A n z t F q p u v w s N : M.Domain}
variable {ρ K l : M.Domain}

variable (l : M.Models KP) in
/-- 四个实参依次为参数、低级见证、输入、输出。程序内部的返回槽写入输入 x。 -/
set_predicate Rj_cell_d / rj_cell_m (ω c X a i s p w x y) in M using (kp_pair_l l),l.1 :=
  ⟪∃ z ∈ X, ∃ u ∈ X, (Se_quad_d(z,p,w,x,y) ∧ kpair0_sat_l(u,x,z)) ∧
    Ssk_wit_d(ω,c,X,u,a,i,s,x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 为一条外部四元公式选定一个内部程序及固定初始赋值。
编译先于选择载体，所以程序和赋值可在移位的两端共用。 -/
theoremₛ rj_compile_l (hw : M.IsOmega ω) {φ : Formula 1 4} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ a n F r i s b, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem b ω ∧
      M.IsSetFunctionFromTo I s b ω ∧
      ∀ {c X A R} (sx : Spred_d I c X A R), M.TransitiveSet X → Rd_closed_d X →
      ∀ p w x y, M.mem p X → M.mem w X → M.mem x X → M.mem y X →
        (Rj_cell_d k ω c X a i s p w x y ↔ Rs_sat_d sx φ (fun j => [p,w,x,y].get j)) := by
  haveₛ⟨ψ,s1,cl,read⟩ := rgi_tuple_formula_l Z pr hc
  haveₛ⟨a,n,F,r,v,code,num,prog⟩ := pr_s1_code_l I Z hw s1 cl
  have iw := num_mem_l Z.1 hw (num 0)
  have bw := num_mem_l Z.1 hw (num 1)
  obtainₛ s,fn,_ := ⟪(v 1) ↦ (v 0)⟫ using I via iw
  refine ⟨a,n,F,r,v 0,s,v 1,code,iw,bw,fn,?_⟩
  intro c X A R sx tr cx p w x y px wx xx yx
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let val : Fin 4 → M.Domain := fun j => [p,w,x,y].get j
  have inside : ∀ i, M.mem (val i) X := by rowₛ
  have run {z u} (tag : Se_quad_d z p w x y) (pair : KPair_d M u x z) (ux : M.mem u X) :
      Ssk_wit_d I ω c X u a (v 0) s x ↔ Rs_sat_d sx φ val := by
    let ρ : Env N 1 := ⟨fun _ => ⟨u,ux⟩,fun _ => ⟨u,ux⟩⟩
    have key : Rt_tuple_d (Fin.cases x val) u := by
      haveₛ⟨q,xy,t,wq,pt⟩ := se_quad_l.mp tag
      exact ⟨z,pair,t,pt,q,wq,y,xy,rfl⟩
    refine (prog.default_read_l Z hw sx tr ux code.1 num (num 1)
      (fn.mono_target_l I (cx.naturals_l Z hw xx)) ρ (fun i : Fin 0 => i.elim0) rfl ⟨x,xx⟩).trans
        ((read sx tr _).trans ?_)
    exact rgi_pack_l sx (φ := φ) inside key
  constructor
  · rintro ⟨z,_,u,ux,⟨tag,pair⟩,hit⟩
    exact (run tag pair ux).mp hit
  intro hit
  haveₛ⟨z,key⟩ := rd_quad_exists_l k p w x y
  have zx := key.closed_l k cx px wx xx yx
  haveₛ⟨u,ux,pair⟩ := cx.pair_l k xx zx
  exact ⟨z,zx,u,ux,⟨se_quad_l.mpr key,pair⟩,(run (se_quad_l.mpr key) pair ux).mpr hit⟩

end YesMetaZFC.SetTheory.InnerModel
