import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQueryAppend

/-! # 内部有限赋值列的完整参数代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e S f i y a b r δ V n z t h D q p u v w : M.Domain}
variable {m E s ρ K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (push : Rz_change_d k ω c X D ρ a V C false) (append : Rz_change_d k ω c X D ρ a V E true)
    (cl : Rd_closed_d X)
include Z push append cl

theoremₛ rz_last_l (ia : M.mem i a) (ix : M.mem i X) (da : M.mem δ a)
    (qx : M.mem q X) (ux : M.mem u X) (key : KPair_d M q s p)
    (tag : KPair_d M u t p) (add : Ra_fs_append_d i s t δ) :
    Rz_bit_d k ω c X D ρ a u z ↔
      ∃ r, M.mem r V ∧ Rz_last_d k V ω C E a i δ z r ∧ Rz_bit_d k ω c X D ρ a q r := by
  haveₛ⟨v,vx,iq⟩ := cl.pair_l k ix qx
  have op : Rz_op_d true u v δ := rz_op_l.mpr ⟨i,q,s,p,t,iq,key,tag,add⟩
  rw [append u v δ ux vx da op z]
  constructor
  · rintro ⟨w,wv,move,hit⟩
    haveₛ⟨r,rv,move',yes⟩ := (push v q i vx qx ia iq w).mp hit
    exact ⟨r,rv,⟨w,wv,move,move'⟩,yes⟩
  rintro ⟨r,rv,⟨w,wv,move,move'⟩,yes⟩
  exact ⟨w,wv,move,(push v q i vx qx ia iq w).mpr ⟨r,rv,move',yes⟩⟩

variable (l : M.Models KP) in
private set_predicate Rz_run_d / rz_run_m (V ω C E a c X D ρ p q m) in M using l,l.1 :=
  ⟪∀ t ∈ V, Fn0_d(m,a,t) → ∀ u ∈ X, kpair0_sat_l(u,t,p) → ∀ z ∈ V,
    Rz_bit_d(ω,c,X,D,ρ,a,u,z) ↔ ∃ r ∈ V, Rz_path_d(V,ω,C,E,a,m,t,z,r) ∧
      Rz_bit_d(ω,c,X,D,ρ,a,q,r)⟫

/-- 归纳命题只涉及内部的条目和查询轨迹，允许 m 是非标准自然数。
归纳过程中不收集任何关于原参数加前缀的中间理论。 -/
theoremₛ rz_sequence_bound_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cv : Rd_closed_d V)
    (vx : M.mem V X) (av : M.MemberSubset a V)
    (wa : M.MemberSubset ω a) (px : M.mem p X) (zero : Num_d 0 o) (base : KPair_d M q o p)
    (mw : M.mem m ω) (tV : M.mem t V) (fn : Fn0_d m a t)
    (ux : M.mem u X) (key : KPair_d M u t p) (zv : M.mem z V) :
    Rz_bit_d k ω c X D ρ a u z ↔
      ∃ r, M.mem r V ∧ Rz_path_d k V ω C E a m t z r ∧ Rz_bit_d k ω c X D ρ a q r := by
  have all : ∀ n, M.mem n ω → Rz_run_d k V ω C E a c X D ρ p q n := by
    apply hw.induction
    · obtainₛ S,read := ⟪n ∈ ω | Rz_run_d(V,ω,C,E,a,c,X,D,ρ,p,q,n)⟫ using I
      exact ⟨S,read⟩
    · intro b empty s _ f y _ pair z zv
      have e : Num_d 0 s := by
        intro v vs
        haveₛ⟨i,ib,_⟩ := f.1 _ vs
        exact empty _ ib
      have eq := I.unique pair (num_unique_l Z.1 zero e ▸ base)
      subst y
      refine ⟨fun h => ⟨z,zv,(rz_path_zero_l Z hw cv empty zv).mpr rfl,h⟩,?_⟩
      rintro ⟨r,_,path,hit⟩
      exact ((rz_path_zero_l Z hw cv empty zv).mp path).symm ▸ hit
    intro i iw ih l li t _ ft v vy vt z zv
    haveₛ⟨b,bi,bw⟩ := hw.1.2 _ iw
    obtain rfl := Structure.SuccessorOf.eq Z.1 li bi
    have fn' := fn0_function_l k ft
    haveₛ⟨s,δ,fs,da,add⟩ := ra_fs_append_decomp_l Z li fn'
    have sv := rd_finite_seq_mem_l Z hw cv (av _ da) iw (fs.mono_target_l I av)
    haveₛ⟨w,wx,wp⟩ := cl.pair_l k (tr _ vx _ sv) px
    have ia := wa _ iw
    have ix := tr _ vx _ (av _ ia)
    rw [rz_last_l Z push append cl ia ix da wx vy wp vt add]
    constructor
    · rintro ⟨r,rv,last,hit⟩
      haveₛ⟨y,yv,path,yes⟩ := (ih s sv (fn0_of_function_l k fs) w wx wp r rv).mp hit
      exact ⟨y,yv,(rz_path_step_l Z hw cv bw li fn' add zv).mpr ⟨r,rv,last,path⟩,yes⟩
    rintro ⟨y,yv,path,yes⟩
    haveₛ⟨r,rv,last,rest⟩ := (rz_path_step_l Z hw cv bw li fn' add zv).mp path
    exact ⟨r,rv,last,(ih s sv (fn0_of_function_l k fs) w wx wp r rv).mpr ⟨y,yv,rest,yes⟩⟩
  exact all _ mw t tV fn u ux key z zv

theoremₛ rz_sequence_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cv : Rd_closed_d V)
    (vx : M.mem V X) (av : M.mem a V) (tv : M.TransitiveSet V)
    (wa : M.MemberSubset ω a) (px : M.mem p X) (zero : Num_d 0 o) (base : KPair_d M q o p)
    (mw : M.mem m ω) (tV : M.mem t V) (fn : Fn0_d m a t)
    (ux : M.mem u X) (key : KPair_d M u t p) (zv : M.mem z V) :
    Rz_bit_d k ω c X D ρ a u z ↔
      ∃ r, M.mem r V ∧ Rz_path_d k V ω C E a m t z r ∧ Rz_bit_d k ω c X D ρ a q r :=
  rz_sequence_bound_l Z push append cl hw tr cv vx (tv _ av) wa px zero base mw tV fn ux key zv

end YesMetaZFC.SetTheory.InnerModel
