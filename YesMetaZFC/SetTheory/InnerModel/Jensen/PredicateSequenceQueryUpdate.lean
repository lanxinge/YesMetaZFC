import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterMove
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace

/-! # 从序数实参逐项复原带重复的赋值列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c e d i x y a b δ n z t h p u v w s : M.Domain}

variable (e : Extensional M) (o : Bool) in
/-- 两种参数操作。第一种把 δ 配到最前面，第二种把最前面的下标 i
与 δ 配成一项，添入紧接着的序列 s。两种操作都不改变尾部常量。 -/
set_predicate Rz_op_d / rz_op_m (x y δ) in M using e,o :=
  ⟪if o then
      ∃ a ∈ y, ∃ i ∈ a, ∃ b ∈ y, ∃ u ∈ b, kpair0_sat_l(y,i,u) ∧
        ∃ c ∈ u, ∃ s ∈ c, ∃ d ∈ u, ∃ p ∈ d, kpair0_sat_l(u,s,p) ∧
          ∃ h ∈ x, ∃ t ∈ h, kpair0_sat_l(x,t,p) ∧ Ra_fs_append_d(i,s,t,δ)
    else kpair0_sat_l(x,δ,y)⟫

theoremₛ rz_op_delta_l {n} (o : Bool) (x y δ : Term n) : (rz_op_m o x y δ).IsDelta0 := by
  cases o
  · exact kpair0_delta_l ..
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (kpair0_delta_l ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (ra_fs_append_delta_l ..))))

theoremₛ rz_op_l : Rz_op_d true x y δ ↔
    ∃ i u s p t, KPair_d M y i u ∧ KPair_d M u s p ∧ KPair_d M x t p ∧ Ra_fs_append_d i s t δ := by
  constructor
  · rintro ⟨_,_,i,_,_,_,u,_,key,_,_,s,_,_,_,p,_,tag,_,_,t,_,pair,add⟩
    exact ⟨i,u,s,p,t,key,tag,pair,add⟩
  rintro ⟨i,u,s,p,t,key,tag,pair,add⟩
  haveₛ⟨a,ay,ia⟩ := (kpair_union_l M key _).mpr (.inl rfl)
  haveₛ⟨b,by',ub⟩ := (kpair_union_l M key _).mpr (.inr rfl)
  haveₛ⟨c,cu,sc⟩ := (kpair_union_l M tag _).mpr (.inl rfl)
  haveₛ⟨d,du,pd⟩ := (kpair_union_l M tag _).mpr (.inr rfl)
  haveₛ⟨h,hx,th⟩ := (kpair_union_l M pair _).mpr (.inl rfl)
  exact ⟨a,ay,i,ia,b,by',u,ub,key,c,cu,s,sc,d,du,p,pd,tag,h,hx,t,th,pair,add⟩

theoremₛ Rz_op_d.unique_l (k : M.Models KP) {o : Bool}
    (a : Rz_op_d o x y δ) (b : Rz_op_d o z y δ) : x = z := by
  cases o
  · exact kpair_unique_l M k.1 a b
  haveₛ⟨i,u,s,p,t,key,tag,pair,add⟩ := rz_op_l.mp a
  haveₛ⟨_,_,_,_,v,key',tag',pair',add'⟩ := rz_op_l.mp b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  haveₛ⟨w,cell⟩ := (kp_pair_l k).total i δ
  have eq := k.1.eq_of_same_members t v fun a => (add.mem_l cell k.1 a).trans (add'.mem_l cell k.1 a).symm
  exact kpair_unique_l M k.1 (eq ▸ pair) pair'

end YesMetaZFC.SetTheory.InnerModel
