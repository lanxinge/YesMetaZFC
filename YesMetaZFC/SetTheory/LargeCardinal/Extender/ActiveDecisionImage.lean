import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveDecision

/-! # 正反二择沿共尾嵌入传递

给定目标的两个测试，先把已有的肯定证书都纳入同一个像界。
再扩大源端的界，令它也含决定这批测试所需的两个指标。
于是目标上的真值可以在单一截面中双向读取。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}

private theoremₛ eg_keep_l (sub : M.MemberSubset H X) (ax : M.mem a X) (x : M.Domain) :
    ∃ p, M.mem p X ∧ ∀ W G, M.TransitiveSet W → M.mem p W → M.MemberSubset W X → Ra_cut_d H W G →
      (Eg_yes_d X H a x ↔ Eg_yes_d W G a x) := by
  by_cases yes : Eg_yes_d X H a x
  · obtain_dep ⟨p,ph,t,_,tag,ξ,_,γ,_,code⟩ := yes
    exact ⟨p,sub p ph,fun _ _ tw pw wx cut =>
      ⟨fun _ => Eg_yes_d.restrict_l tw cut (se_quad_l.mp code) tag pw ph,fun h => h.mono_l wx cut⟩⟩
  · exact ⟨a,ax,fun _ _ _ _ wx cut => ⟨fun h => (yes h).elim,fun h => h.mono_l wx cut⟩⟩

variable (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (tz : M.TransitiveSet X') (map : Ra_delta_map_d k X X' j₀) (co : Ra_cofinal_d X' j₀)
    (cl : Ra_closed_d H X) (fin : Ra_fin_map_d k X H X' H' j₀)
    (sub : M.MemberSubset H' X') (ready : Eg_ready_d ω d X V H)
include lim lx tz map co cl fin sub ready

theoremₛ Eg_ready_d.image_l (nw : M.mem n ω) (nn : Rd_entry_d n n' j₀)
    (sp : Ep_space_d d n D) (dd : Rd_entry_d D D' j₀)
    (tv : M.mem T V) (tt : Rd_entry_d T T' j₀) (xt : M.mem x T') (yt : M.mem y T')
    (zz : M.mem z X') (oz : M.IsOrdinal z) (az : M.mem a X') (inj : Co_inj0_d n' z a)
    (xd : M.MemberSubset x D') (diff : Rd_fun_d .diff D' x D' y) :
    Eg_yes_d X' H' a x ↔ ¬ Eg_yes_d X' H' a y := by
  obtain_dep ⟨p,pz,keep⟩ := eg_keep_l sub az x
  obtain_dep ⟨r,rz,hold⟩ := eg_keep_l sub az y
  obtain_dep ⟨U,U',uu,_,_,all⟩ := fin.cover_l Z ⟨β,lim.1,lx⟩ co [a,z,p,r] (by
    intro u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption) ⟨p,pz⟩
  have ux := map.inject.1.input_mem_of_pairMember uu
  obtain_dep ⟨q,qx,key⟩ := ready n nw D sp U ux T tv
  obtain_dep ⟨t,tx,pair⟩ := cl.1.pair_l k ux qx
  obtain_dep ⟨s,sb,W,lw,tw⟩ := (ja_limit_l K lim lx t).mp tx
  have wx := ja_value_mem_l K sb lw lx
  have tr := ja_value_trans_l K lw
  obtain ⟨uw,qw⟩ := pair.mem_l M tr tw
  obtain_dep ⟨G,cut⟩ := ra_cut_exists_l k H W
  have test := key W tr (ja_value_closed_l K (lim.1.mem sb) lw).1 (ja_value_trans_l K lx W wx) qw G cut
  obtain_dep ⟨W',wy,ww⟩ := map.inject.1.2.2 W wx
  obtain_dep ⟨G',_,gg⟩ := map.inject.1.2.2 G (cl.2 _ wx _ cut)
  have check : Eg_decide_d n' D' U' T' W' G' := by
    transferₛ from test via map.delta using [nn,dd,uu,tt,ww,gg,k,eg_decide_delta_l] reading eg_decide_sat_l
  have tr' := fin.transitive ww tr
  have into := tr' U' ((fin.member uu ww).mp uw)
  have cap := fin.cut ww gg cut
  have left := keep W' G' tr' (into _ (all p (by simp))) (tz W' wy) cap
  have right := hold W' G' tr' (into _ (all r (by simp))) (tz W' wy) cap
  exact left.trans ((check z (all z (by simp)) oz a (all a (by simp)) inj x xt y yt xd diff).trans
    (not_congr right).symm)

end YesMetaZFC.SetTheory.LargeCardinal
