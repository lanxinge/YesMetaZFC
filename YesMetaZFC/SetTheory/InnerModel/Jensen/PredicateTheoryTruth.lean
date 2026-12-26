import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryQueries
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureLocal
open scoped YesMetaZFC.Tactic.Slim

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

/-- 同一条固定查询在任意表上按 f 检索完整理论的各个条目。 -/
def Rth_reader_d (X θ D H v : M.Domain) : Prop :=
  ∀ κ, M.mem κ θ → ∀ f, M.mem f X → ∀ Q, Rth_at_d D κ f Q → ∀ i,
    Rd_entry_d i v Q ↔ M.mem i κ ∧ ∃ w, Rd_entry_d w i f ∧ M.mem w H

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
include tx oa lx hs amen lev

omit ot plot tx oa lx hs amen lev in
/-- 每一行都有跨载体相同的读取程序。分支只取决于行号是否为零。 -/
theoremₛ rth_readers_l (n : M.Domain) :
    ∃ j, M.mem j ω ∧ ∀ {c X θ D ρ A α B R H}, M.IsOrdinal θ → M.MemberSubset θ X →
      M.IsOrdinal α → Ja_value_d A α X → Spred_d I c X B R → Ra_closed_d B X →
      Rth_level_d k ω c X θ n D ρ → Rth_plot_d k ω c X θ n H →
        ∃ v, M.mem v X ∧ Rth_label_d X j v ∧ Rth_reader_d X θ D H v := by
  by_cases zero : Num_d 0 n
  · haveₛ⟨j,jw,col⟩ := rth_lookup_l Z hw false
    refine ⟨j,jw,?_⟩
    intro c X θ D ρ A α B R H ot tx oa lx hs amen lev plot
    have tr := ja_value_trans_l K lx
    have small κ (kt : M.mem κ θ) : M.MemberSubset κ X := fun x h => tx x (ot.transitive κ kt x h)
    haveₛ⟨v,vx,tag,query⟩ := col oa lx hs amen
    have base := lev.zero_l zero
    refine ⟨v,vx,tag,fun κ kt f fx Q read i =>
      (query.base_l base read (ot.mem kt) (small _ kt)).trans (and_congr_right fun _ => ?_)⟩
    rw [rth_lookup_zero_l tr fx]
    refine exists_congr fun w => and_congr_right fun wi => ?_
    have wx := (rd_entry_transitive_l tr fx wi).1
    constructor
    · rintro ⟨a,p,z,tag,hit⟩
      haveₛ⟨t,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := p) hw
      exact (plot w).mpr ⟨wx,a,p,z,tag,t,.inl ⟨zero,tab⟩,(tab z).mpr hit⟩
    · intro yes
      haveₛ⟨_,a,p,z,tag,t,tab,zt⟩ := (plot w).mp yes
      rcases tab with ⟨_,tab⟩ | ⟨j,jn,_⟩
      · exact ⟨a,p,z,tag,(tab z).mp zt⟩
      · exact (zero j jn).elim
  · haveₛ⟨j,jw,col⟩ := rth_lookup_l Z hw true
    refine ⟨j,jw,?_⟩
    intro c X θ D ρ A α B R H ot tx oa lx hs amen lev plot
    have tr := ja_value_trans_l K lx
    have small κ (kt : M.mem κ θ) : M.MemberSubset κ X := fun x h => tx x (ot.transitive κ kt x h)
    haveₛ⟨v,vx,tag,query⟩ := col oa lx hs amen
    haveₛ⟨m,_,G,σ,mn,prev,step⟩ := lev.unfold_l.2.2.resolve_left fun h => zero h.1
    have sx : M.MemberSubset σ X := fun x h => tx x (prev.unfold_l.2.1.sub_l ot x h)
    refine ⟨v,vx,tag,fun κ kt f fx Q read i =>
      (query.next_l amen.1 sx step read (ot.mem kt) (small _ kt)).trans (and_congr_right fun _ => ?_)⟩
    constructor
    · rintro ⟨b,bs,q,qX,T,tX,hit,u,tag,yes⟩
      haveₛ⟨w,wi,a,p,z,code,y,call,ok⟩ := (rth_lookup_next_l tr fx amen.1 (sx _ bs) qX tX tag).mp yes
      haveₛ⟨t,tab⟩ := rth_positive_exists_l Z hw c X G σ a p
      exact ⟨w,wi,(plot w).mpr ⟨(rd_entry_transitive_l tr fx wi).1,a,p,z,code,t,
        .inr ⟨m,mn.predecessor_mem,G,σ,mn,prev,tab⟩,(tab z).mpr ⟨b,bs,q,qX,T,tX,hit,y,call,ok⟩⟩⟩
    · rintro ⟨w,wi,yes⟩
      haveₛ⟨_,a,p,z,code,t,tab,zt⟩ := (plot w).mp yes
      rcases tab with ⟨empty,_⟩ | ⟨m',_,G',σ',mn',prev',tab⟩
      · exact (empty _ mn.predecessor_mem).elim
      have eq := mn.predecessor_eq Z.1 (hw.members_areOrdinals k m prev.unfold_l.1) mn'
      subst m'
      obtain ⟨rfl,rfl⟩ := prev'.unique_l Z hw ot prev
      haveₛ⟨b,bs,q,qX,T,tX,hit,y,call,ok⟩ := (tab z).mp zt
      haveₛ⟨u,tag⟩ := rd_quad_exists_l k f b q T
      exact ⟨b,bs,q,qX,T,tX,hit,u,tag,(rth_lookup_next_l tr fx amen.1 (sx _ bs) qX tX tag).mpr
        ⟨w,wi,a,p,z,code,y,call,ok⟩⟩

/-- 统一使用一个查询编号 v。只在检查条目时才指定被读的参数和序数界。 -/
theoremₛ Rth_plot_d.reader_l : ∃ v j, M.mem v X ∧ M.mem j ω ∧ Rth_label_d X j v ∧ Rth_reader_d X θ D H v := by
  haveₛ⟨j,jw,col⟩ := rth_readers_l Z hw n
  haveₛ⟨v,vx,tag,read⟩ := col ot tx oa lx hs amen lev plot
  exact ⟨v,j,vx,jw,tag,read⟩

include kt full

/-- 低输入可以指定一整个三元组，参数和实参不必分别固定。 -/
theoremₛ Rth_plot_d.codes_l (fx : M.mem f X) :
    ∃ E, M.mem E X ∧ ∀ i, M.mem i E ↔ M.mem i κ ∧ ∃ w, Rd_entry_d w i f ∧ M.mem w H := by
  haveₛ⟨v,_,vx,_,_,query⟩ := plot.reader_l via []
  haveₛ⟨Q,qx,tab⟩ := full f fx
  haveₛ⟨E,ex,cut⟩ := amen.1.exists_l k .fiber qx vx qx
  exact ⟨E,ex,fun i => (cut i).trans (query _ kt _ fx _ tab i)⟩

theoremₛ Rth_plot_d.cut_l (fx) (fn : M.IsSetInjectionFromTo I f U κ)
    (cut : Ra_cut_d H U W) : M.mem W X := by
  haveₛ⟨E,ex,read⟩ := plot.codes_l via []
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
  haveₛ⟨V,g,_,tr,uv,gx,inj⟩ := ja_container_l via []
  haveₛ⟨f,fx,fn⟩ := ja_restrict_injection_l Z lim.1 level gx ux (sub _ kt) inj (tr U uv)
  balance [plot.cut_l, lim.1]

end YesMetaZFC.SetTheory.InnerModel
