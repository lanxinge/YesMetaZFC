import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowChain
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHereditary

/-! # 每步只需在高遗传片段中记录一个五元组

前三项记传递载体、过渡图和层高的号码。另两项记初段表和本步新代表的号码。
五元组的整列在背景中选择。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ τ G T W₀ W₁ i j X Y Z₀ C₀ B Q U f g N : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t P F V d S v : D.Domain} (w : Dj_window_model_d l o t P F V d S)
  (inf : D.IsInfiniteCardinal J o v) (vt : D.mem v t)
  (fn : Fn0_d ω F.val G)
variable {u H : D.Domain}
  (reg : D.IsRegularCardinal J u) (vu : D.mem v u) (wu : M.mem ω u.val) (hh : H_d J u H)
  (chain : Dj_window_chain_d k ω v.val t.val P.val d.val V.val S.val G T)
include w fn reg vu wu hh chain

variable (p : M.Models KP) in
set_predicate Dj_window_record_d / dj_window_record_m (τ P G T n z) in M using p,p.1 :=
  ⟪∃ m X Y f U R a b c l, KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,X,T) ∧
    rd_entry0_sat_l(m,Y,T) ∧ rd_entry0_sat_l(n,f,G) ∧ mc_value_sat_l(X,X,U) ∧
    Dj_hull_incl_d(X,Y,R) ∧ mc_value_sat_l(X,τ,a) ∧ mc_value_sat_l(X,P,b) ∧
    mc_value_sat_l(Y,f,c) ∧ Rd_triple_d(l,a,b,c) ∧ Rd_triple_d(z,U,R,l)⟫

private theoremₛ dj_window_record_l {n} (nw : M.mem n ω) :
    ∃ z, M.mem z H.val ∧ Dj_window_record_d k t.val P.val G T n z := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨m,s,mw⟩ := hw.1.2 n nw
  obtain_dep ⟨A,g⟩ := chain.graph
  obtain_dep ⟨X,_,nx⟩ := g.2.2 n nw
  obtain_dep ⟨Y,_,my⟩ := g.2.2 m mw
  obtain_dep ⟨f,_,nf⟩ := fn.2.1 n nw
  have tv := image_transitive_l e im.full w.trans
  have model := image_smem_l e im.inj im.full l k w.model
  obtain_dep ⟨U,_,_,cx⟩ := (chain.stage nx).code_l Z hw tv model
  obtain_dep ⟨N,_,_,cy⟩ := (chain.stage my).code_l Z hw tv model
  have uh := cx.mem_l C hw reg vu hh (chain.stage nx).1
  have nh := cy.mem_l C hw reg vu hh (chain.stage my).1
  obtain_dep ⟨R,rh,inc,_⟩ := cx.inclusion_l C hw reg vu wu hh (chain.stage nx).1 cy (chain.stage my).1
    (chain.increasing n m X Y s.predecessor_mem nx my)
  obtain ⟨_,_,tx,px⟩ := chain.base nx
  obtain_dep ⟨a,au,at'⟩ := cx.inverse.2 t.val tx
  obtain_dep ⟨b,bu,bp⟩ := cx.inverse.2 P.val px
  obtain_dep ⟨c,cn,cf⟩ := cy.inverse.2 f (chain.rows s nf my)
  have ht : M.TransitiveSet H.val := image_transitive_l e im.full (ZF.h_transitive_l J W hh)
  have cl := im_rd_closed_l k l im (h_rd_closed_l (dj_core_zfc_l C hw) (dj_core_omega_l Z hw)
    reg.isLimitOrdinal wu hh)
  obtain_dep ⟨q,triple⟩ := pc_triple_exists_l k a b c
  obtain_dep ⟨z,tag⟩ := pc_triple_exists_l k U R q
  have qh := cl .triple a b c (ht U uh a au) (ht U uh b bu) (ht N nh c cn) q (rd_triple_value_l Z.1 triple)
  have zh := cl .triple U R q uh rh qh z (rd_triple_value_l Z.1 tag)
  exact ⟨z,zh,m,X,Y,f,U,R,a,b,c,q,s,nx,my,nf,cx.carrier_l Z,inc,((cx.entry_l Z).mp at').2,
    ((cx.entry_l Z).mp bp).2,((cy.entry_l Z).mp cf).2,triple,tag⟩

theoremₛ Dj_window_chain_d.reserve_l :
    ∃ p, Fn0_d ω H.val p ∧
      ∀ n z, Rd_entry_d n z p → Dj_window_record_d k t.val P.val G T n z := by
  let φ : BinarySchema 4 := ⟨closedₛ dj_window_record_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [t.val,P.val,G,T].get i,fun _ => G⟩
  have sat n z : φ.denote ρ n z ↔ Dj_window_record_d k t.val P.val G T n z :=
    readₛ dj_window_record_sat_l k ..
  obtain_dep ⟨p,fp,select⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := H.val) (by
    intro n nw
    obtain_dep ⟨z,zh,code⟩ := dj_window_record_l C hw w fn reg vu wu hh chain nw
    exact ⟨z,zh,(sat n z).mpr code⟩)
  exact ⟨p,fn0_of_function_l k fp,fun n z nz => (sat n z).mp (select n z nz)⟩

end YesMetaZFC.SetTheory.InnerModel
