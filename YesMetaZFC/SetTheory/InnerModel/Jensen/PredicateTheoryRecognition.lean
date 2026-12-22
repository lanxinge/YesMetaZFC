import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryTruth

/-! # 由逐项真值核对完整理论

取含候选记录的较早层 Y。所有可能的真条目以及候选表的全部成员
均在 Y 中，故在 Y 上逐个比较即可同时排除遗漏和多余项。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (l : M.Models KP) in
private set_predicate Rth_verify_d / rth_verify_m (Y P w) in M using l,l.1 :=
  ⟪∃ a ∈ Y, ∃ p ∈ Y, ∃ t ∈ Y, rd_triple0_sat_l(w,a,p,t) ∧ KP.ord0_sat_l(a) ∧
    ∀ z ∈ Y, z ∈ t ↔ ∃ v ∈ P, rd_triple0_sat_l(v,a,p,z)⟫

private theoremₛ rth_verify_delta_l {d} (Y P w : Term d) :
    (rth_verify_m Y P w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.conj (KP.ord0_delta_l ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_triple0_delta_l ..))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rth_level_d.record_l (lev : Rth_level_d k ω c X θ n D ρ) :
    M.mem w D ↔ ∃ a p t, Rd_triple_d w a p t ∧ Rth_at_d D a p t := by
  constructor
  · intro wd
    have tag : ∃ a p t, Rd_triple_d w a p t := by
      rcases lev.unfold_l.2.2 with ⟨_,base⟩ | ⟨_,_,_,_,_,_,next⟩
      · balance via [(base w).mp wd]
      · balance via [(next w).mp wd]
    balance via [tag]
  · rintro ⟨a,p,t,tag,v,vd,code⟩
    exact pn_triple_unique_l Z.1 code tag ▸ vd

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ n D ρ)
    (plot : Rth_plot_d k ω c X θ n H)
include hw lim lx ht lev plot

private theoremₛ rth_verify_l (aθ : M.mem α θ) (ly : Ja_value_d A α Y) (wy : M.mem w Y)
    (cut : Ra_cut_d H Y P) : M.mem w D ↔ Rth_verify_d Y P w := by
  have oy := lim.1.mem aθ
  have tr := ja_value_trans_l K ly
  have cl := (ja_value_closed_l K oy ly).1
  have yx := ja_value_trans_l K lx _ (ja_value_mem_l K aθ ly lx)
  have sy := ja_nat_subset_l Z hw ly wy
  have read {a p t} (ay : M.mem a Y) (py : M.mem p Y) (tab : Rth_table_d k ω c X θ n a p t)
      (z) (zy : M.mem z Y) : M.mem z t ↔ ∃ v, M.mem v P ∧ Rd_triple_d v a p z := by
    constructor
    · intro zt
      obtain_dep ⟨v,tag⟩ := pc_triple_exists_l k a p z
      have vy := cl .triple a p z ay py zy v (rd_triple_value_l Z.1 tag)
      have vh := (plot.read_l Z hw lim.1 tab (yx _ vy) tag).mpr zt
      exact ⟨v,(ra_cut_iff_l.mp cut v).mpr ⟨vy,vh⟩,tag⟩
    · rintro ⟨v,vp,tag⟩
      have ⟨vy,vh⟩ := (ra_cut_iff_l.mp cut v).mp vp
      exact (plot.read_l Z hw lim.1 tab (yx _ vy) tag).mp vh
  rw [lev.record_l Z]
  constructor
  · rintro ⟨a,p,t,tag,row⟩
    obtain ⟨at',_,_,tab⟩ := (lev.entry_l Z hw lim.1).mp row
    have ⟨u,pt,au⟩ := tag
    obtain ⟨ay,uy⟩ := au.mem_l M tr wy
    obtain ⟨py,ty⟩ := pt.mem_l M tr uy
    exact ⟨a,ay,p,py,t,ty,tag,lim.1.mem at',read ay py tab⟩
  · rintro ⟨a,ay,p,py,t,ty,tag,ord,check⟩
    obtain_dep ⟨Q,tab⟩ := lev.table_l Z hw a p
    have all := tab.bounded_l Z hw cl sy (tr a ay)
    have eq : t = Q := Z.1.eq_of_same_members t Q fun z =>
      ⟨fun zt => (read ay py tab z (tr _ ty _ zt)).mpr ((check z (tr _ ty _ zt)).mp zt),
        fun zq => (check z (all z zq)).mpr ((read ay py tab z (all z zq)).mp zq)⟩
    exact ⟨a,p,t,tag,(lev.entry_l Z hw lim.1).mpr ⟨(ht a).mpr ⟨yx _ ay,ord⟩,yx _ py,yx _ ty,eq.symm ▸ tab⟩⟩

theoremₛ Rth_level_d.closed_l (cl : Ra_closed_d H X) : Ra_closed_d D X := by
  refine ⟨cl.1,?_⟩
  intro U ux W cut
  obtain_dep ⟨α,aθ,Y,ly,uy⟩ := (ja_limit_l K lim lx _).mp ux
  have yx := ja_value_mem_l K aθ ly lx
  obtain_dep ⟨P,row⟩ := ra_cut_exists_l k H Y
  have px := cl.2 Y yx P row
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rth_verify_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ rth_verify_delta_l .. }
  let η : Env M 2 := ⟨Fin.cases Y (fun _ => P),fun _ => X⟩
  have sat w : ψ.toUnarySchema.denote η w ↔ Rth_verify_d Y P w := readₛ rth_verify_sat_l k ..
  obtain_dep ⟨V,vx,read⟩ := ja_separation_l Z lim.1 lx ux ψ η (Fin.cases yx (fun _ => px))
  have eq : V = W := Z.1.eq_of_same_members V W fun w => (read w).trans
    ((and_congr_right fun wu => (sat w).trans
      (rth_verify_l Z hw lim lx ht lev plot aθ ly (ja_value_trans_l K ly U uy w wu) row).symm).trans
        (ra_cut_iff_l.mp cut w).symm)
  exact eq ▸ vx

end YesMetaZFC.SetTheory.InnerModel
