import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryQueries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureLocal

/-! # 可变参数的完整理论真值关系

以 ⟨a,p,z⟩ 表示条目 z 在 T(a,p) 中为真。若本级所有 κ 理论都在载体内，
则在任一可编号到 κ 的集合上，整张可变参数的真值关系可以一次取出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (l : M.Models KP) in
set_predicate Rth_plot_d / rth_plot_m (ω c X θ n H) in M using l,l.1 :=
  ⟪∀ w, w ∈ H ↔ w ∈ X ∧ ∃ a p z, rd_triple0_sat_l(w,a,p,z) ∧
    ∃ t, Rth_table_d(ω,c,X,θ,n,a,p,t) ∧ z ∈ t⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ rth_plot_l (ω c X θ n : M.Domain) : ∃ H, Rth_plot_d k ω c X θ n H := by
  obtainₛ H,read := ⟪w ∈ X | ∃ a p z, rd_triple0_sat_l(w,a,p,z) ∧
    ∃ t, Rth_table_d(ω,c,X,θ,n,a,p,t) ∧ z ∈ t⟫
  exact ⟨H,read⟩

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (plot : Rth_plot_d k ω c X θ n H)
include hw ot plot

theoremₛ Rth_plot_d.read_l (tab : Rth_table_d k ω c X θ n a p t)
    (wx : M.mem w X) (tag : Rd_triple_d w a p z) : M.mem w H ↔ M.mem z t := by
  refine (plot w).trans ⟨?_,fun yes => ⟨wx,a,p,z,tag,t,tab,yes⟩⟩
  rintro ⟨_,_,_,_,code,_,other,yes⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  exact other.unique_l Z hw ot tab ▸ yes

variable (tx : M.MemberSubset θ X) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (amen : Ra_closed_d B X)
    (lev : Rth_level_d k ω c X θ n D ρ) (kt : M.mem κ θ) (full : Rth_full_d X D κ)
include tx oa lx hs amen lev kt full

/-- 低输入可以指定一整个三元组，参数和实参不必分别固定。 -/
theoremₛ Rth_plot_d.codes_l (fx : M.mem f X) :
    ∃ E, M.mem E X ∧ ∀ i, M.mem i E ↔ M.mem i κ ∧ ∃ w, Rd_entry_d w i f ∧ M.mem w H := by
  have tr := ja_value_trans_l K lx
  have kx := ot.transitive κ kt
  have kX : M.MemberSubset κ X := fun x h => tx x (kx x h)
  obtain_dep ⟨Q,qx,read⟩ := full f fx
  rcases lev.unfold_l.2.2 with ⟨empty,base⟩ | ⟨m,_,G,σ,mn,prev,step⟩
  · obtain_dep ⟨v,vx,query⟩ := rth_lookup_l Z hw oa lx hs amen false
    obtain_dep ⟨E,ex,cut⟩ := amen.1.exists_l k .fiber qx vx qx
    refine ⟨E,ex,fun i => (cut i).trans ((query.base_l base read (ot.mem kt) kX).trans
      (and_congr_right fun _ => ?_))⟩
    rw [rth_lookup_zero_l tr fx]
    refine exists_congr fun w => and_congr_right fun wi => ?_
    have wx := (rd_entry_transitive_l tr fx wi).1
    constructor
    · rintro ⟨a,p,z,tag,hit⟩
      obtain_dep ⟨t,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := p) hw
      exact (plot w).mpr ⟨wx,a,p,z,tag,t,.inl ⟨empty,tab⟩,(tab z).mpr hit⟩
    · intro yes
      obtain_dep ⟨_,a,p,z,tag,t,tab,zt⟩ := (plot w).mp yes
      rcases tab with ⟨_,tab⟩ | ⟨j,jn,_⟩
      · exact ⟨a,p,z,tag,(tab z).mp zt⟩
      · exact (empty j jn).elim
  · obtain_dep ⟨v,vx,query⟩ := rth_lookup_l Z hw oa lx hs amen true
    obtain_dep ⟨E,ex,cut⟩ := amen.1.exists_l k .fiber qx vx qx
    have sx : M.MemberSubset σ X := fun x h => tx x (prev.unfold_l.2.1.sub_l ot x h)
    refine ⟨E,ex,fun i => (cut i).trans ((query.next_l amen.1 sx step read (ot.mem kt) kX).trans
      (and_congr_right fun _ => ?_))⟩
    constructor
    · rintro ⟨b,bs,q,qX,T,tX,hit,u,tag,yes⟩
      obtain_dep ⟨w,wi,a,p,z,code,y,call,ok⟩ :=
        (rth_lookup_next_l tr fx amen.1 (sx _ bs) qX tX tag).mp yes
      obtain_dep ⟨t,tab⟩ := rth_positive_exists_l Z hw c X G σ a p
      exact ⟨w,wi,(plot w).mpr ⟨(rd_entry_transitive_l tr fx wi).1,a,p,z,code,t,
        .inr ⟨m,mn.predecessor_mem,G,σ,mn,prev,tab⟩,(tab z).mpr ⟨b,bs,q,qX,T,tX,hit,y,call,ok⟩⟩⟩
    · rintro ⟨w,wi,yes⟩
      obtain_dep ⟨_,a,p,z,code,t,tab,zt⟩ := (plot w).mp yes
      rcases tab with ⟨empty,_⟩ | ⟨m',_,G',σ',mn',prev',tab⟩
      · exact (empty _ mn.predecessor_mem).elim
      have eq := mn.predecessor_eq Z.1 (hw.members_areOrdinals k m prev.unfold_l.1) mn'
      subst m'
      obtain ⟨rfl,rfl⟩ := prev'.unique_l Z hw ot prev
      obtain_dep ⟨b,bs,q,qX,T,tX,hit,y,call,ok⟩ := (tab z).mp zt
      obtain_dep ⟨u,tag⟩ := rd_quad_exists_l k f b q T
      exact ⟨b,bs,q,qX,T,tX,hit,u,tag,(rth_lookup_next_l tr fx amen.1 (sx _ bs) qX tX tag).mpr
        ⟨w,wi,a,p,z,code,y,call,ok⟩⟩

theoremₛ Rth_plot_d.cut_l (fx : M.mem f X) (fn : M.IsSetInjectionFromTo I f U κ)
    (cut : Ra_cut_d H U W) : M.mem W X := by
  obtain_dep ⟨E,ex,read⟩ := plot.codes_l Z hw ot tx oa lx hs amen lev kt full fx
  apply ja_preimage_mem_l Z oa lx fx ex
  intro w
  rw [ra_cut_iff_l.mp cut w]
  chaseₛ

omit ot tx oa lx in
theoremₛ Rth_plot_d.closed_l (lim : M.IsLimitOrdinal θ) (level : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (num : Ra_local_size_d κ θ X) : Ra_closed_d H X := by
  have sub : M.MemberSubset θ X := fun i h => ((ht i).mp h).1
  refine ⟨amen.1,?_⟩
  intro U ux W cut
  obtain_dep ⟨V,g,_,tr,uv,gx,inj⟩ := ja_container_l Z hw lim level ht kt num ux
  obtain_dep ⟨f,fx,fn⟩ := ja_restrict_injection_l Z lim.1 level gx ux (sub _ kt) inj (tr U uv)
  exact plot.cut_l Z hw lim.1 sub lim.1 level hs amen lev kt full fx fn cut

end YesMetaZFC.SetTheory.InnerModel
