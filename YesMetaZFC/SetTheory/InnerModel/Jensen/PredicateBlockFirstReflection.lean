import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockColumnValue
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLineBlock

/-! # 由一个非空界处的一级真表恢复初等性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d i x y a b A V n t h D q p v : M.Domain}
variable {w β η E B T U ξ ρ σ τ θ K ε l : M.Domain}

variable (ε : Extensional M) in
/-- 复制只向前传递低于投射的真理论三元组。 -/
set_predicate Rth_lift_d / rth_lift_m (j D ρ V σ) in M using ε :=
  ⟪∀ a b p q T U, rd_entry0_sat_l(a,b,j) → rd_entry0_sat_l(p,q,j) →
    rd_entry0_sat_l(T,U,j) → a ∈ ρ ∧ Rth_at_d(D,a,p,T) → b ∈ σ ∧ Rth_at_d(V,b,q,U)⟫

/-- 表中的单一实参同时记录查询点和有限赋值。 -/
def Rgi_pack_d {I : kpair_convention_l.Interpretation M}
    (sx : Spred_d I c X A R) {l : Nat} (φ : Formula 1 l) (x p : M.Domain) : Prop :=
  ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) ∧ Rt_tuple_d (Fin.cases x v) p ∧ Rs_sat_d sx φ v

theoremₛ rgi_pack_l {I : kpair_convention_l.Interpretation M}
    (sx : Spred_d I c X A R) {l : Nat} {φ : Formula 1 l} {v : Fin l → M.Domain}
    (inside : ∀ i, M.mem (v i) X) (tag : Rt_tuple_d (Fin.cases x v) p) :
    Rgi_pack_d sx φ x p ↔ Rs_sat_d sx φ v := by
  refine ⟨?_,fun h => ⟨v,inside,tag,h⟩⟩
  rintro ⟨w,_,other,hit⟩
  have eq : w = v := funext fun i => congrFun (rt_tuple_inj_l other tag) i.succ
  exact eq ▸ hit

/-- 低于投射时有整张真表，将其送出就能同时查询全部实参。 -/
theoremₛ Rth_lift_d.tables_l {l : M.Models KP}
    (lev : Rth_level_d l ω c X θ n D ρ) (fn : M.IsSetFunctionFromTo (kp_pair_l l) j X Y)
    (lift : Rth_lift_d j D ρ E τ) (ar : M.mem a ρ)
    (ab : Rd_entry_d a b j) (pq : Rd_entry_d p q j) :
    ∃ T U, Rth_at_d D a p T ∧ Rd_entry_d T U j ∧ Rth_at_d E b q U := by
  haveₛ⟨T,tx,hit⟩ := lev.unfold_l.2.1.2 a ar p (fn.input_mem_of_pairMember pq)
  chaseₛ [fn] at T as ⟨U,_,tu⟩
  exact ⟨T,U,hit,tu,(lift _ _ _ _ _ _ ab pq tu ⟨ar,hit⟩).2⟩

/-- 对再高一级的存在块，直接送出三元组和矩阵见证。
这里不反射目标中的额外见证，也不需要一级双向初等性。 -/
theoremₛ Rth_lift_d.up_l {k : M.Models KP}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) e Y B S)
    (map : Spred_s0map_d (kp_pair_l k) c R e S j sx.1 sy.1) (lift : Rth_lift_d j D ρ E τ)
    {l : Nat} {φ : Formula 1 (l+3)} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    {v w : Fin l → M.Domain} (val : ∀ i, Rd_entry_d (v i) (w i) j)
    (hit : Rg_block_d sx D ρ φ v) : Rg_block_d sy E τ φ w := by
  have fn := map.inject.1
  haveₛ⟨T,tx,p,px,a,ax,ok,ar,line⟩ := hit
  chaseₛ [fn] at T as ⟨U,uy,tu⟩
  chaseₛ [fn] at p as ⟨q,qy,pq⟩
  chaseₛ [fn] at a as ⟨b,by',ab⟩
  refine ⟨U,uy,q,qy,b,by',?_,lift _ _ _ _ _ _ ab pq tu ⟨ar,line⟩⟩
  let x : Fin (l+3) → M.Domain := Fin.cases a (Fin.cases p (Fin.cases T v))
  let y : Fin (l+3) → M.Domain := Fin.cases b (Fin.cases q (Fin.cases U w))
  have xy : ∀ i, Rd_entry_d (x i) (y i) j := Fin.cases ab (Fin.cases pq (Fin.cases tu val))
  let η : Env (smdl_structure_l (kp_pair_l k) (R := R) sx.1.2.1) (l+3) :=
    ⟨fun i => ⟨x i,fn.input_mem_of_pairMember (xy i)⟩,fun _ => ⟨a,ax⟩⟩
  let ξ : Env (smdl_structure_l (kp_pair_l k) (R := S) sy.1.2.1) (l+3) :=
    ⟨fun i => ⟨y i,fn.output_mem_of_pairMember (xy i)⟩,fun _ => ⟨b,by'⟩⟩
  exact (rs_sat_iff_l sy hc ξ).mpr
    (map.sigma1_forward_l (kp_pair_l k) pr hc η ξ xy ((rs_sat_iff_l sx hc η).mp ok))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (map : Ra_delta_map_d k X Y j)
include Z hw sx sy tx ty cx cy map

/-- 只要能在一个非空界处传递任意参数的一级真表，
纯集合语言的有界初等图就能双向读取带谓词的一级存在式。 -/
theoremₛ Rth_lift_d.first_l (ht : Ra_height_d θ X)
    (zero : Num_d 0 n) (lev : Rth_level_d k ω c X θ n D ρ)
    (dst : Rth_level_d k ω e Y β n E τ)
    (lift : Rth_lift_d j D ρ E τ) (ar : M.mem a ρ) (xa : M.mem x a)
    (ot : M.IsOrdinal θ) :
    Spred_s1map_d I c R e S j sx.1 sy.1 := by
  have fn := map.inject.1
  haveₛ⟨ax,oa⟩ := (ht _).mp (lev.unfold_l.2.1.sub_l ot _ ar)
  have xx := tx _ ax _ xa
  chaseₛ [fn] at a as ⟨b,by',ab⟩
  chaseₛ [fn] at x as ⟨y,_,xy⟩
  have ob : M.IsOrdinal b := by
    transferₛ from oa via map.delta using [ab,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have yb : M.mem y b := by transferₛ from xa via map.delta using [xy,ab] reading Formula.satisfies_mem_iff
  refine ⟨map.inject,?_⟩
  intro l φ hc pr η ξ val
  haveₛ⟨ψ,s1,cl,read⟩ := rgi_tuple_formula_l Z pr hc
  haveₛ⟨t,tt,src,out⟩ := map.column_l Z hw sx sy tx ty cx cy s1 cl
    (Φ := Rgi_pack_d sx φ) (Ψ := Rgi_pack_d sy φ) (read sx tx) (read sy ty)
  let v := fun i => (η.bound i).val
  let w := fun i => (ξ.bound i).val
  haveₛ⟨p,tag⟩ := rt_tuple_exists_l k (Fin.cases x v)
  have px := rd_tuple_mem_l k cx tag (Fin.cases xx fun i => (η.bound i).property)
  chaseₛ [fn] at p as ⟨q,_,pq⟩
  have pair := map.record_l Z tx (w := Fin.cases y w) (Fin.cases xy val) tag pq
  haveₛ⟨T,U,left,tu,right⟩ := lift.tables_l lev fn ar ab pq
  have one := (src.base_l (lev.zero_l zero) left oa (tx _ ax) (x := x)).trans
    ((and_iff_right xa).trans ((rgi_pack_l sx (fun i => (η.bound i).property) tag).trans
      (rs_sat_iff_l sx hc η)))
  have two := (out.base_l (dst.zero_l zero) right ob (ty _ by') (x := y)).trans
    ((and_iff_right yb).trans ((rgi_pack_l sy (fun i => (ξ.bound i).property) pair).trans
      (rs_sat_iff_l sy hc ξ)))
  have bit : Rd_entry_d x t T ↔ Rd_entry_d y t U := by
    transferₛ via map.delta using [xy,tt,tu,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact one.symm.trans (bit.trans two)

end YesMetaZFC.SetTheory.InnerModel
