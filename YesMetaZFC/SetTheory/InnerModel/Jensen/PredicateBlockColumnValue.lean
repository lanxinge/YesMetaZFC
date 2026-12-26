import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockCommonColumn

/-! # 查询列固定与有限记录的像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j i x y b r A t q p v w η B s K : M.Domain}
variable {l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 对同一列，两边执行同一个程序。列号和长度为一的序数赋值都被图固定。 -/
theoremₛ Ra_delta_map_d.column_l (hw : M.IsOmega ω)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (map : Ra_delta_map_d k X Y j) {φ : Formula 1 2} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    {Φ Ψ : M.Domain → M.Domain → Prop}
    (src : ∀ η : Env (smdl_structure_l I (R := R) sx.1.2.1) 2,
      Formula.satisfies η φ ↔ Φ (η.bound 0).val (η.bound 1).val)
    (dst : ∀ η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2,
      Formula.satisfies η φ ↔ Ψ (η.bound 0).val (η.bound 1).val) :
    ∃ t, Rd_entry_d t t j ∧ Rth_query_d k ω c X t Φ ∧ Rth_query_d k ω e Y t Ψ := by
  haveₛ⟨t,i,iw,⟨b,s,bw,fn,tag⟩,read⟩ := rth_uniform_l Z hw pr hc
  haveₛ⟨x,xx⟩ := sx.1.2.1
  haveₛ⟨y,yy⟩ := sy.1.2.1
  have wx := cx.naturals_l Z hw xx
  have wy := cy.naturals_l Z hw yy
  have fixed r (rw : M.mem r ω) := map.natural_l Z hw tx rw (wx _ rw)
  have ss := map.fixed_tuple_l Z hw tx cx xx fixed bw (fn0_of_function_l k fn)
  exact ⟨t,map.fixed_pair_l Z cx (fixed _ iw) ss tag,(read tx cx wx sx).2.2 src,(read ty cy wy sy).2.2 dst⟩

/-- 将任意有限记录的像逐坐标认回。 -/
theoremₛ Spred_s0map_d.record_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (map : Spred_s0map_d I c R e S j sx.1 sy.1)
    {l : Nat} {v w : Fin (l+1) → M.Domain} (val : ∀ i, Rd_entry_d (v i) (w i) j)
    (tag : Rt_tuple_d v p) (pq : Rd_entry_d p q j) : Rt_tuple_d w q := by
  have fn := map.inject.1
  induction l generalizing p q with
  | zero =>
    change p = v 0 at tag
    subst p
    exact fn.1.2 _ _ _ pq (val 0)
  | succ l ih =>
    haveₛ⟨r,key,rest⟩ := tag
    have rx := (key.mem_l M tx (fn.input_mem_of_pairMember pq)).2
    chaseₛ [fn] at r as ⟨s,_,rs⟩
    exact ⟨s,(map.kpair_l k sx sy tx ty (val 0) rs pq).mp key,ih (fun i => val i.succ) rest rs⟩

end YesMetaZFC.SetTheory.InnerModel
