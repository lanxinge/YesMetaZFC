import YesMetaZFC.Model.SetTheory.Embedding.ApproachClub
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryHull
import YesMetaZFC.SetTheory.Collapse.Club
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 正则遗传层上的连续初等壳链

在同一个 club 上认出每个逆坍塌的临界点、原像的大小和前面坍塌的高度界。
不假定任一阶段对可数列封闭。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Lr_stage_d / lr_stage_m (ω μ W B R i H N D σ) in M using l,l.1,(kp_pair_l l) :=
  ⟪Lr_prefix_d(R,i,H) ∧ Lr_inverse_d(H,N,σ) ∧ spred_emb_sat_l(ω,N,D,W,B,σ) ∧
    wd_crit_sat_l(N,σ,i,μ)⟫

section
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
    (mc : M.mem μ χ) (high : M.IsRegularCardinal I χ) (hh : H_d I χ W)
    (bw : M.MemberSubset B W) (ma : M.mem μ A) (aw : M.MemberSubset A W) (small : Fc_below_d I ω μ A)
include hw wm reg mc high hh bw ma aw small

theoremₛ lr_h_chain_l :
    ∃ T K R L, Lr_approach_d k ω μ W A T K R ∧ Oc_club_d μ L ∧
      ∀ i, M.mem i L → M.IsLimitOrdinal i ∧
        ∃ H N D σ, Lr_stage_d k ω μ W B R i H N D σ ∧ Ra_closed_d D N ∧
          M.MemberSubset A H ∧ M.MemberSubset H W ∧ M.Equinumerous I H i ∧
          (¬ M.IsCofinality I ω i → Fc_internal_d I ω H) ∧
          ∀ j, M.mem j i → ∀ P, Lr_prefix_d R j P →
            ∃ a, M.mem a i ∧ Lr_above_d k μ j P a := by
  have lim := high.isLimitOrdinal
  have wc := lim.1.transitive μ mc ω wm
  have mw := ZF.h_ordinal_l I Z lim hh mc
  have tw := ZF.h_transitive_l I Z hh
  obtain_dep ⟨c,S,model⟩ := spred_exists_l I Z ⟨μ,mw⟩ bw
  obtain_dep ⟨u,E,G,T,D,K,g⟩ := ssk_exists_l I C hw c model.1.2.1
  have tm := ZF.countable_product_l I Z hw (scode_countable_l I Z hw g.codes)
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) g.labels
  obtain_dep ⟨R,h⟩ := lr_approach_l C hw wm reg (lim.1.transitive μ mc) high hh aw small g.graph tm
  obtain_dep ⟨L,club,correct⟩ := h.club_l C hw wm reg
  refine ⟨T,K,R,L,h,club,fun i il => ?_⟩
  have im := club.1.1 i il
  obtain ⟨li,read⟩ := correct i il
  obtain_dep ⟨H,part⟩ := h.prefix_l Z im
  obtain ⟨trace,size,above⟩ := read H part
  have hw' := (h.small_l Z im part).1
  obtain ⟨ah,cl⟩ := h.closed_l Z im part li hw
  obtain_dep ⟨d,Q,sub,elem⟩ := selem_of_skolem_l I Z hw model.1 g.codes hw'
    (g.point_mem_l I Z hw model.1 cl) (g.closed_l I hw' cl)
  obtain_dep ⟨N,P,F,σ,tn,iso,emb,bij,inv,_⟩ := spred_selem_collapse_l Z hw tw model sub elem
  have back : Lr_inverse_d k H N σ := ⟨tn,bij.1,bij.2,fun x y a b xa yb =>
    (iso.member a b x y ((inv a x).mp xa) ((inv b y).mp yb)).symm⟩
  have cn := spred_rud_closed_l I Z hw emb tn tw (ra_h_closed_l C hw high hh wc B)
  have mi := iso.segment_l Z tn li.1.transitive (ah μ ma) (fun x => (trace x).trans and_comm)
  have fix := iso.fixed_l Z tn (h.indices_l Z im part) li.1.transitive
  have crit : Wd_crit_d I N σ i μ :=
    ⟨li.1,(iso.function.bound_l mi).2,reg.isCardinal.1,(inv μ i).mpr mi,
      fun eq => KP.mem_irrefl_d k μ (eq ▸ im),fun x xi => (inv x x).mpr (fix x xi)⟩
  exact ⟨li,H,N,P,σ,⟨part,back,emb,crit⟩,cn,ah,hw',size,h.internal_l Z hw im part li,above⟩

end
end YesMetaZFC.SetTheory
