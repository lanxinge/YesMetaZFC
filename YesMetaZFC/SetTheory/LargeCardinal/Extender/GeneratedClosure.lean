import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedPull
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage

/-! # 有限支撑生成部分的 rudimentary 闭性

把三份代表函数的值域取并。逐点计算只需这份并集的一步 rud 扩张，
由源的收集性质得到代表函数，再把求值方程送入目标。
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

variable (l : M.Models KP) (o : Rd_sym) in
private set_predicate Eg_rud_at_d / eg_rud_at_m (T f g h w s) in M using l,l.1,o :=
  ⟪∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, rd_entry0_sat_l(s,x,f) ∧ rd_entry0_sat_l(s,y,g) ∧
    rd_entry0_sat_l(s,z,h) ∧ rd_graph_sat_l(x,y,z,w)⟫

private theoremₛ eg_rud_at_delta_l (o : Rd_sym) {l} (T f g h w s : Term l) :
    (eg_rud_at_m o T f g h w s).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_graph_delta_l ..))))))

variable (l : M.Models KP) (o : Rd_sym) in
private set_predicate Eg_rud_d / eg_rud_m (D T V f g h F) in M using l,l.1,o :=
  ⟪∀ s ∈ D, ∃ w ∈ V, rd_entry0_sat_l(s,w,F) ∧ Eg_rud_at_d(T,f,g,h,w,s)⟫

private theoremₛ eg_rud_delta_l (o : Rd_sym) {l} (D T V f g h F : Term l) :
    (eg_rud_m o D T V f g h F).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (eg_rud_at_delta_l ..)))

include Z in
private theoremₛ eg_compute_l (src : Eg_source_d ω d X) (nw : M.mem n ω) (sp : Ep_space_d d n D)
    (o : Rd_sym) (fx : M.mem f X) (gx : M.mem g X) (hx : M.mem h X)
    (ff : Fn0_d D X f) (fg : Fn0_d D X g) (fh : Fn0_d D X h) :
    ∃ T V F, M.mem T X ∧ M.mem V X ∧ M.mem F X ∧ Fn0_d D T f ∧ Fn0_d D T g ∧ Fn0_d D T h ∧
      Fn0_d D V F ∧ Eg_rud_d o D T V f g h F := by
  have cl := src.closed
  obtain_dep ⟨A,ax,rf⟩ := cl.exists_l k .range fx fx fx
  obtain_dep ⟨B,bx,rg⟩ := cl.exists_l k .range gx gx gx
  obtain_dep ⟨C,cx,rh⟩ := cl.exists_l k .range hx hx hx
  obtain_dep ⟨U,ux,ab⟩ := cl.union_l k ax bx
  obtain_dep ⟨T,tx,uc⟩ := cl.union_l k ux cx
  have f₀ := ff.retarget_l (C := T) fun s y h =>
    (uc y).mpr (.inl ((ab y).mpr (.inl ((rf y).mpr ⟨s,h⟩))))
  have g₀ := fg.retarget_l (C := T) fun s y h =>
    (uc y).mpr (.inl ((ab y).mpr (.inr ((rg y).mpr ⟨s,h⟩))))
  have h₀ := fh.retarget_l (C := T) fun s y h => (uc y).mpr (.inr ((rh y).mpr ⟨s,h⟩))
  obtain_dep ⟨W,step⟩ := rd_step_exists_l k T
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ (eg_rud_at_m o) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ eg_rud_at_delta_l .. }
  let ρ : Env M 4 := ⟨fun i => [T,f,g,h].get i,fun _ => X⟩
  have sat w s : φ.toBinarySchema.denote ρ w s ↔ Eg_rud_at_d o T f g h w s :=
    readₛ eg_rud_at_sat_l k o ..
  obtain_dep ⟨F,V,Fx,vx,fn,read⟩ := src.collect nw sp tx step φ ρ
    (Fin.cases tx (Fin.cases fx (Fin.cases gx (Fin.cases hx (fun i => i.elim0))))) (by
      intro s sd
      obtain_dep ⟨x,xt,sx⟩ := f₀.2.1 s sd
      obtain_dep ⟨y,yt,sy⟩ := g₀.2.1 s sd
      obtain_dep ⟨z,zt,sz⟩ := h₀.2.1 s sd
      obtain_dep ⟨w,_,op⟩ := cl.exists_l k o (src.transitive T tx x xt)
        (src.transitive T tx y yt) (src.transitive T tx z zt)
      exact ⟨w,(step w).mpr (.inr ⟨o,x,y,z,xt,yt,zt,op⟩),(sat w s).mpr ⟨x,xt,y,yt,z,zt,sx,sy,sz,op⟩⟩)
  exact ⟨T,V,F,tx,vx,Fx,f₀,g₀,h₀,fn,fun s sd =>
    (fn.2.1 s sd).imp fun w h => ⟨h.1,h.2,(sat w s).mp (read s w h.2)⟩⟩

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
include hw src emb crit

theoremₛ Eg_at_d.rud_l (nw : M.mem n ω) (seed : Fn0_d n d' q)
    (a : Eg_at_d X j d n q x) (b : Eg_at_d X j d n q y) (c : Eg_at_d X j d n q z)
    {o : Rd_sym} (op : Rd_fun_d o x y z w) : Eg_at_d X j d n q w := by
  obtain_dep ⟨D,D',_,sp,dd,sp'⟩ := src.spaces_l Z hw emb crit.image nw
  obtain_dep ⟨f,fx,sf,f',ff,qx⟩ := a
  obtain_dep ⟨g,gx,sg,g',gg,qy⟩ := b
  obtain_dep ⟨h,hx,sh,h',hh,qz⟩ := c
  obtain_dep ⟨T,V,F,tx,vx,Fx,tf,tg,th,tf',law⟩ := eg_compute_l Z src nw sp o fx gx hx
    (sf.at_l Z.1 sp) (sg.at_l Z.1 sp) (sh.at_l Z.1 sp)
  obtain_dep ⟨U,_,tu⟩ := emb.inject.1.2.2 T tx
  obtain_dep ⟨B,_,vb⟩ := emb.inject.1.2.2 V vx
  obtain_dep ⟨F',_,FF⟩ := emb.inject.1.2.2 F Fx
  have lift : Eg_rud_d o D' U B f' g' h' F' := by
    transferₛ from law via emb.delta using [dd,tu,vb,ff,gg,hh,FF,eg_rud_delta_l o] reading eg_rud_sat_l
  have push {l r} (lr : Rd_entry_d l r j) (fn : Fn0_d D T l) : Fn0_d D' U r := by
    transferₛ from fn via emb.delta using [dd,tu,lr,fn0_delta_l] reading fn0_sat_l
  obtain_dep ⟨v,_,qv,x',_,y',_,z',_,qx',qy',qz',act⟩ := lift q ((sp' q).mpr seed)
  obtain rfl := (fn0_function_l k (push ff tf)).1.2 q x x' qx qx'
  obtain rfl := (fn0_function_l k (push gg tg)).1.2 q y y' qy qy'
  obtain rfl := (fn0_function_l k (push hh th)).1.2 q z z' qz qz'
  exact ⟨F,Fx,⟨D,sp,tf'.mono_target_l (src.transitive _ vx)⟩,F',FF,rd_fun_unique_l Z.1 act op ▸ qv⟩

theoremₛ Eg_span_d.rud_l (cd : M.MemberSubset χ d')
    (a : Eg_span_d ω X j d χ x) (b : Eg_span_d ω X j d χ y) (c : Eg_span_d ω X j d χ z)
    {o : Rd_sym} (op : Rd_fun_d o x y z w) : Eg_span_d ω X j d χ w := by
  obtain_dep ⟨n,q,nw,h,s,t,u⟩ := a.joint_l Z hw src emb crit cd b c
  exact ⟨n,nw,q,h,s.rud_l Z hw src emb crit nw (h.1.mono_target_l cd) t u op⟩

end YesMetaZFC.SetTheory.LargeCardinal
