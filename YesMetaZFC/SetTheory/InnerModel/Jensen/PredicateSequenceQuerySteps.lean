import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryChange

/-! # 序列参数的内部查询轨迹
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω j f i x y a r δ V n z m E s K C z' l : M.Domain}

variable (k : M.Models KP) in
/-- 去掉实参列的末项 δ。先把图的末对拆成下标与值，再去掉下标。 -/
set_predicate Rz_last_d / rz_last_m (V ω C E a i δ z z') in M using k :=
  ⟪∃ r ∈ V, Rp_move_d(V,V,ω,E,a,δ,z,r) ∧ Rp_move_d(V,V,ω,C,a,i,r,z')⟫

theoremₛ rz_last_delta_l {n} (V ω C E a i δ z z' : Term n) :
    (rz_last_m V ω C E a i δ z z').IsDelta0 :=
  .existsMem _ (.conj (rp_move_delta_l ..) (rp_move_delta_l ..))

variable (k : M.Models KP) in
/-- 第 i 个节点是关于长度 i 前缀的查询。公式从最后一个节点
反向走到第零个节点，沿途只量化 V 中的有限记录。 -/
set_predicate Rz_path_d / rz_path_m (V ω C E a m s z z') in M using k,k.1 :=
  ⟪∃ l ∈ ω, KP.succ0_sat_l(l,m) ∧ ∃ f ∈ V, fn0_sat_l(l,V,f) ∧
    (∃ o ∈ l, num0_sat_l[0] (o) ∧ rd_entry0_sat_l(o,z',f)) ∧ rd_entry0_sat_l(m,z,f) ∧
    ∀ i ∈ m, ∃ j ∈ l, KP.succ0_sat_l(j,i) ∧ ∃ δ ∈ a, rd_entry0_sat_l(i,δ,s) ∧
      ∃ x ∈ V, ∃ y ∈ V, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,f) ∧
        Rz_last_d(V,ω,C,E,a,i,δ,y,x)⟫

theoremₛ rz_path_delta_l {n} (V ω C E a m s z z' : Term n) :
    (rz_path_m V ω C E a m s z z').IsDelta0 :=
  .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .conj (fn0_delta_l ..) <|
    .conj (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..))) <|
    .conj (rd_entry0_delta_l ..) <| .forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <|
    .existsMem _ <| .conj (rd_entry0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rz_last_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rz_path_zero_l (hw : M.IsOmega ω) (cv : Rd_closed_d V)
    (zero : Num_d 0 o) (zv : M.mem z V) :
    Rz_path_d k V ω C E a o s z z' ↔ z = z' := by
  constructor
  · rintro ⟨_,_,_,f,_,fn,⟨_,_,empty,init⟩,last,_⟩
    obtain rfl := num_unique_l Z.1 zero empty
    exact (fn0_function_l k fn).1.2 _ _ _ last init
  intro eq
  subst z'
  haveₛ⟨l,step,lw⟩ := hw.1.2 o (num_mem_l Z.1 hw zero)
  obtainₛ f,fn,read := ⟪l ↦ z⟫ using I via zv
  have fv := rd_finite_seq_mem_l Z hw cv zv lw fn
  have first := (read o z).mpr ⟨step.predecessor_mem,rfl⟩
  exact ⟨l,lw,step,f,fv,fn0_of_function_l k fn,⟨o,step.predecessor_mem,zero,first⟩,first,
    fun i io => (zero _ io).elim⟩

end YesMetaZFC.SetTheory.InnerModel
