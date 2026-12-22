import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateExpansionColumns

/-! # 带标号真值图的截面

在一个传递且对基本运算封闭的集合 V 上读取真值图。只要界 a 在 V 中，
任一理论表的全部可能条目均落在 V 中。因此可以用有界公式核验整表，
而真值图的可截取性已经保证每张表属于当前宏层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (e : Extensional M) (j : Nat) in
set_predicate Rwc_entry_d / rwc_entry_m (V F a p z) in M using e,j :=
  ⟪∃ t ∈ V, rd_triple0_sat_l(t,a,p,z) ∧ ∃ w ∈ F, ra_tag_sat_l(V,w,t)⟫

theoremₛ rwc_entry_delta_l {d} (j : Nat) (V F a p z : Term d) :
    (rwc_entry_m j V F a p z).IsDelta0 :=
  .existsMem _ (.conj (rd_triple0_delta_l ..) (.existsMem _ (ra_tag_delta_l ..)))

theoremₛ rd_closed_delta_l {d} (V : Term d) : (rd_closed_m V).IsDelta0 := rd_step_delta_l ..

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (plot : Rth_plot_d k ω c Y θ n P) {j : Nat} (col : Rnm_tagged_d j Y P E)
include hw ot plot col

theoremₛ Rth_plot_d.local_l (cv : Rd_closed_d V) (vy : M.MemberSubset V Y) (cut : Ra_cut_d E V F)
    (av : M.mem a V) (pv : M.mem p V) (zv : M.mem z V) (tab : Rth_table_d k ω c Y θ n a p T) :
    M.mem z T ↔ Rwc_entry_d j V F a p z := by
  constructor
  · intro zt
    obtain_dep ⟨t,code⟩ := pc_triple_exists_l k a p z
    have tv := cv .triple a p z av pv zv t (rd_triple_value_l Z.1 code)
    obtain_dep ⟨w,wv,tag⟩ := cv.tag_l k j tv
    have tp := (plot.read_l Z hw ot tab (vy _ tv) code).mpr zt
    exact ⟨t,tv,code,w,(ra_cut_iff_l.mp cut w).mpr
      ⟨wv,(col t (vy _ tv) w (vy _ wv) (tag.mono_l vy)).mpr tp⟩,tag⟩
  · rintro ⟨t,tv,code,w,wf,tag⟩
    obtain ⟨wv,we⟩ := (ra_cut_iff_l.mp cut w).mp wf
    exact (plot.read_l Z hw ot tab (vy _ tv) code).mp
      ((col t (vy _ tv) w (vy _ wv) (tag.mono_l vy)).mp we)

theoremₛ Rth_plot_d.verify_l (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (vy : M.MemberSubset V Y)
    (cut : Ra_cut_d E V F) (av : M.mem a V) (pv : M.mem p V) (tt : M.mem T V)
    (lev : Rth_level_d k ω c Y θ n D ρ) :
    Rth_table_d k ω c Y θ n a p T ↔ ∀ z, M.mem z V → (M.mem z T ↔ Rwc_entry_d j V F a p z) := by
  refine ⟨fun tab _ zv => plot.local_l Z hw ot col cv vy cut av pv zv tab,fun test => ?_⟩
  obtain_dep ⟨Q,tab⟩ := lev.table_l Z hw a p
  have qv := tab.bounded_l Z hw cv (cv.naturals_l Z hw av) (tv a av)
  have same z zv := (test z zv).trans (plot.local_l Z hw ot col cv vy cut av pv zv tab).symm
  have eq := Z.1.eq_of_same_members T Q fun z =>
    ⟨fun zt => (same z (tv _ tt _ zt)).mp zt,fun zq => (same z (qv _ zq)).mpr zq⟩
  exact eq.symm ▸ tab

theoremₛ Rth_level_d.column_top_l (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y)
    (ht : Ra_height_d θ Y) (cl : Ra_closed_d E Y) (lev : Rth_level_d k ω c Y θ n D ρ) : ρ = θ := by
  rcases lev.unfold_l.2.1.1 with eq | ⟨rt,no⟩
  · exact eq
  apply False.elim
  apply no
  intro p py
  obtain_dep ⟨_,V,_,vy,⟨δ,od,lv,_⟩,rv,pv⟩ := ja_layer_pair_l Z lb ly ht ((ht _).mp rt).1 py
  have cv := (ja_value_closed_l K od lv).1
  have sy := ja_value_trans_l K ly V vy
  obtain_dep ⟨F,cut⟩ := ra_cut_exists_l k E V
  obtain_dep ⟨T,tab⟩ := lev.table_l Z hw ρ p
  have tv := tab.bounded_l Z hw cv (ja_nat_subset_l Z hw lv rv) (ja_value_trans_l K lv ρ rv)
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ rwc_entry_m j (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ rwc_entry_delta_l .. }
  let η : Env M 4 := ⟨fun i => [V,F,ρ,p].get i,fun _ => Y⟩
  have sat z : ψ.denote η z ↔ Rwc_entry_d j V F ρ p z := readₛ rwc_entry_sat_l Z.1 j ..
  obtain_dep ⟨Q,qy,sep⟩ := ja_separation_l Z lb.1 ly vy ψ η
    (Fin.cases vy (Fin.cases (cl.2 _ vy _ cut) (Fin.cases (sy _ rv) (Fin.cases py (fun i => i.elim0)))))
  have eq := Z.1.eq_of_same_members T Q fun z => (and_iff_right_of_imp (tv z)).symm.trans
    ((and_congr_right fun zv => (plot.local_l Z hw ot col cv sy cut rv pv zv tab).trans (sat z).symm).trans
      (sep z).symm)
  have ty := eq.symm ▸ qy
  exact ⟨T,ty,(lev.entry_l Z hw ot).mpr ⟨rt,py,ty,tab⟩⟩

end YesMetaZFC.SetTheory.InnerModel
