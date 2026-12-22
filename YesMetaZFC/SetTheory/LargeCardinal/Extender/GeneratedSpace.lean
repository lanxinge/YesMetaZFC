import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SingletonSeed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSource

/-! # 有限支撑求值所在的函数空间

先将包含全部较短函数空间的有限核验表送到目标。由后继方程反读，
源中 dⁿ 的像确实是背景中全部 j(d)ⁿ，包含外部取的每个有限支撑。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

/- 在 X 中用函数 f，于给定的支撑 q 取值 y。 -/
set_predicate Eg_at_d / eg_at_m (X j d n q y) in M :=
  ⟪∃ f ∈ X, Ep_fun_d(d,X,n,f) ∧ Ee_value_d(j,q,f,y)⟫

set_predicate Eg_span_d / eg_span_m (ω X j d χ y) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, ∃ q, Co_inj0_d(n,χ,q) ∧ Eg_at_d(X,j,d,n,q,y)⟫

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (image : Rd_entry_d d d' j)
include hw src emb image

/-- 输入界 d 只需有像，允许长扩张子使用高于临界点的输入界。 -/
theoremₛ Eg_source_d.space_l (nw : M.mem n ω) (sp : Ep_space_d d n D) (dd : Rd_entry_d D D' j) :
    Ep_space_d d' n D' := by
  have space : M.IsFunctionSpace I D n d := fun t => (sp t).trans ⟨fn0_function_l k,fn0_of_function_l k⟩
  have dx := emb.inject.1.input_mem_of_pairMember image
  have wx := src.closed.naturals_l Z hw dx
  obtain_dep ⟨m,R,G,mx,rx,gx,cert⟩ := rd_finite_space_cert_l Z hw src.closed wx dx
    (fun i h => (src.space i h).imp fun _ t =>
      ⟨t.1,fun q => (t.2 q).trans ⟨fn0_function_l k,fn0_of_function_l k⟩⟩) nw space
  have nn := emb.natural_l Z hw src.transitive nw (wx n nw)
  obtain_dep ⟨b,_,mb⟩ := emb.inject.1.2.2 m mx
  obtain_dep ⟨S,_,rs⟩ := emb.inject.1.2.2 R rx
  obtain_dep ⟨H,_,gh⟩ := emb.inject.1.2.2 G gx
  have new : Ra_fs_cert_d d' n D' b S H := by
    transferₛ from cert via emb.delta using [image,nn,dd,mb,rs,gh,ra_fs_cert_delta_l] reading ra_fs_cert_sat_l
  exact fun q => (new.space_l Z hw q).trans ⟨fn0_of_function_l k,fn0_function_l k⟩

theoremₛ Eg_source_d.spaces_l (nw : M.mem n ω) :
    ∃ D D', M.mem D X ∧ Ep_space_d d n D ∧ Rd_entry_d D D' j ∧ Ep_space_d d' n D' := by
  obtain_dep ⟨D,dx,sp⟩ := src.space n nw
  obtain_dep ⟨D',_,dd⟩ := emb.inject.1.2.2 D dx
  exact ⟨D,D',dx,sp,dd,src.space_l Z hw emb image nw sp dd⟩

omit src hw image in
/-- 临界点以下的短列逐点不动。这里连有限性都无需假设。 -/
theoremₛ Wd_crit_d.fixed_seq_l (crit : Wd_crit_d I X j d d') (md : M.mem m d) (hx : M.mem h X) (fn : Fn0_d m d h) :
    Rd_entry_d h h j := by
  obtain_dep ⟨H,_,hh⟩ := emb.inject.1.2.2 h hx
  have mm := crit.fixed _ md
  have ft : Fn0_d m d' H := by
    transferₛ from fn via emb.delta using [mm,crit.image,hh,fn0_delta_l] reading fn0_sat_l
  have eq : h = H := by
    apply (fn.mono_target_l (crit.ordinal_image.transitive d (crit.moves_l Z emb))).ext_l Z.1 ft
    intro i im
    obtain_dep ⟨r,rd,ir⟩ := fn.2.1 i im
    have ii := crit.fixed i (crit.ordinal.transitive m md i im)
    have rr := crit.fixed r rd
    have ir' : Rd_entry_d i r H := by
      transferₛ from ir via emb.delta using [ii,rr,hh,rd_entry0_delta_l] reading rd_entry0_sat_l
    exact ⟨r,ir,ir'⟩
  exact eq.symm ▸ hh

/-- 用源函数的值域给目标值一个属于像的集合界。 -/
theoremₛ Eg_at_d.enclose_l (nw : M.mem n ω)
    (rep : Eg_at_d X j d n q y) : ∃ B B', M.mem B X ∧ Rd_entry_d B B' j ∧ M.mem y B' := by
  obtain_dep ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw emb image nw
  obtain_dep ⟨f,fx,fun',g,fg,val⟩ := rep
  obtain_dep ⟨B,bx,ran⟩ := src.closed.exists_l k .range fx fx fx
  obtain_dep ⟨B',_,bb⟩ := emb.inject.1.2.2 B bx
  have fn := (fun'.at_l Z.1 sp).retarget_l (C := B) (fun x z xz => (ran z).mpr ⟨x,xz⟩)
  have gt : Fn0_d D' B' g := by
    transferₛ from fn via emb.delta using [dd,bb,fg,fn0_delta_l] reading fn0_sat_l
  exact ⟨B,B',bx,bb,(gt.bound_l val).2⟩

theoremₛ Eg_span_d.mem_l (ty : M.TransitiveSet Y)
    (rep : Eg_span_d ω X j d χ y) : M.mem y Y := by
  obtain_dep ⟨n,nw,_,_,at'⟩ := rep
  obtain_dep ⟨_,B,_,bb,yb⟩ := at'.enclose_l Z hw src emb image nw
  exact ty B (emb.inject.1.output_mem_of_pairMember bb) y yb

end YesMetaZFC.SetTheory.LargeCardinal
