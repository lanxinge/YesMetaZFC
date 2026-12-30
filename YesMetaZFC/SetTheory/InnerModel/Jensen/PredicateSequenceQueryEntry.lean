import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryInduction

/-! # 把整个理论条目作为一个实参
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e j d i x a b r V n z t D q p u v m E s : M.Domain}
variable {ρ K C l : M.Domain}

/-- 把条目的三个分量依次配到原参数前面。
纸面上用 ⟨i,j,s,p⟩ 表示，实际有序对均向右结合。 -/
def Rz_frame_d (x p u : M.Domain) : Prop :=
  ∃ i j s, Rd_triple_d x i j s ∧ Rd_quad_d u i j s p

variable (k : M.Models KP) in
/-- 把含一个条目参数的查询 z 译成不带该参数的查询 r。 -/
set_predicate Rz_frame_move_d / rz_frame_move_m (V ω C E a x z r) in M using k,k.1 :=
  ⟪∃ i ∈ a, ∃ j ∈ ω, ∃ s ∈ V, ∃ m ∈ ω, ∃ o ∈ a, ∃ u ∈ V, ∃ v ∈ V, ∃ t ∈ V,
    rd_triple0_sat_l(x,i,j,s) ∧ fn0_sat_l(m,a,s) ∧ num0_sat_l[0] (o) ∧
    Rp_move_d(V,V,ω,C,a,i,z,u) ∧ Rp_move_d(V,V,ω,C,a,j,u,v) ∧
    Rz_path_d(V,ω,C,E,a,m,s,v,t) ∧ Rp_move_d(V,V,ω,C,a,o,t,r)⟫

theoremₛ rz_frame_move_delta_l {n} (V ω C E a x z r : Term n) :
    (rz_frame_move_m V ω C E a x z r).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_triple0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (num0_delta_l ..) <|
    .conj (rp_move_delta_l ..) <| .conj (rp_move_delta_l ..) <|
    .conj (rz_path_delta_l ..) (rp_move_delta_l ..)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Rth_scope_d.frame_l (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (ax : M.mem a X) (wa : M.MemberSubset ω a) (px : M.mem p X) (xx : M.mem x X)
    (scope : Rth_scope_d ω a x) : ∃ u, M.mem u X ∧ Rz_frame_d x p u := by
  haveₛ⟨i,ia,_,_,r,_,ir,j,jw,_,_,s,_,js,_⟩ := scope
  have sx := (js.mem_l M tr (ir.mem_l M tr xx).2).2
  haveₛ⟨u,tag⟩ := rd_quad_exists_l k i j s p
  exact ⟨u,tag.closed_l k cl (tr _ ax _ ia) (tr _ ax _ (wa _ jw)) sx px,
    i,j,s,⟨r,js,ir⟩,tag⟩

theoremₛ Rz_frame_d.move_bound_l
    (push : Rz_change_d k ω c X D ρ a V C false) (append : Rz_change_d k ω c X D ρ a V E true)
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (cv : Rd_closed_d V)
    (vx : M.mem V X) (av : M.MemberSubset a V)
    (wa : M.MemberSubset ω a) (px : M.mem p X) (ux : M.mem u X)
    (scope : Rth_scope_d ω a x) (key : Rz_frame_d x p u) :
    Rz_bit_d k ω c X D ρ a u z ↔
      ∃ r, M.mem r V ∧ Rz_frame_move_d k V ω C E a x z r ∧ Rz_bit_d k ω c X D ρ a p r := by
  haveₛ⟨i,j,s,code,t,sp,v,jt,iv⟩ := key
  haveₛ⟨ia,jw,m,mw,fn⟩ := (rth_scope_l k code).mp scope
  have sv := rd_finite_seq_mem_l Z hw cv (av _ ia) mw (fn.mono_target_l I av)
  haveₛ⟨o,zero,ow⟩ := hw.1.1
  have oa := wa _ ow
  haveₛ⟨q,qx,op⟩ := cl.pair_l k (tr _ vx _ (av _ oa)) px
  have vX := (iv.mem_l M tr ux).2
  have tx := (jt.mem_l M tr vX).2
  have first := push _ _ _ ux vX ia iv z
  have second := push _ _ _ vX tx (wa _ jw) jt
  have last := push _ _ _ qx px oa op
  constructor
  · intro yes
    haveₛ⟨b,bv,step,hit⟩ := first.mp yes
    haveₛ⟨d,dv,more,ok⟩ := (second b).mp hit
    haveₛ⟨e,ev,path,found⟩ :=
      (rz_sequence_bound_l Z push append cl hw tr cv vx av wa px zero op mw sv (fn0_of_function_l k fn)
        tx sp dv).mp ok
    haveₛ⟨r,rv,end',ans⟩ := (last e).mp found
    exact ⟨r,rv,⟨i,ia,j,jw,s,sv,m,mw,o,oa,b,bv,d,dv,e,ev,code,fn0_of_function_l k fn,
      zero,step,more,path,end'⟩,ans⟩
  rintro ⟨r,rv,⟨_,_,_,_,_,_,l,lw,_,_,b,bv,d,dv,e,ev,tag,fs,empty,step,more,path,end'⟩,yes⟩
  obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag
  obtain rfl := num_unique_l Z.1 (show Num_d 0 o from zero) empty
  have ok := (rz_sequence_bound_l Z push append cl hw tr cv vx av wa px zero op lw sv fs tx sp dv).mpr
    ⟨e,ev,path,(last e).mpr ⟨r,rv,end',yes⟩⟩
  exact first.mpr ⟨b,bv,step,(second b).mpr ⟨d,dv,more,ok⟩⟩

theoremₛ Rz_frame_d.move_l
    (push : Rz_change_d k ω c X D ρ a V C false) (append : Rz_change_d k ω c X D ρ a V E true)
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (cv : Rd_closed_d V)
    (vx : M.mem V X) (tv : M.TransitiveSet V) (av : M.mem a V)
    (wa : M.MemberSubset ω a) (px : M.mem p X) (ux : M.mem u X)
    (scope : Rth_scope_d ω a x) (key : Rz_frame_d x p u) :
    Rz_bit_d k ω c X D ρ a u z ↔
      ∃ r, M.mem r V ∧ Rz_frame_move_d k V ω C E a x z r ∧ Rz_bit_d k ω c X D ρ a p r :=
  key.move_bound_l Z push append hw tr cl cv vx (tv _ av) wa px ux scope

end YesMetaZFC.SetTheory.InnerModel
