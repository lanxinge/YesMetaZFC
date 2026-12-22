import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveQueryImage

/-! # 对一批支撑和测试同时决定正反两项

只要支撑和测试分别取自一个给定的旧集合，就能为全部肯定回答
选择同一对片段指标。故正反二择可在单个截面上检验。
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

variable (l : M.Models KP) in
set_predicate Eg_decide_d / eg_decide_m (n D U T W G) in M using l,l.1 :=
  ⟪∀ z ∈ U, KP.ord0_sat_l(z) → ∀ a ∈ U, Co_inj0_d(n,z,a) →
    ∀ x ∈ T, ∀ y ∈ T, x ⊆ D → rd_graph_sat_l[Rd_sym.diff] (D,x,D,y) →
      (Eg_yes_d(W,G,a,x) ↔ ¬ Eg_yes_d(W,G,a,y))⟫

theoremₛ eg_decide_delta_l {m} (n D U T W G : Term m) : (eg_decide_m n D U T W G).IsDelta0 :=
  .forallMem _ <| .imp (KP.ord0_delta_l ..) <| .forallMem _ <| .imp (co_inj0_delta_l ..) <|
    .forallMem _ <| .forallMem _ <| .imp (.atom ..) <| .imp (rd_graph_delta_l ..) <|
    .iff (eg_yes_delta_l ..) (.neg (eg_yes_delta_l ..))

def Eg_ready_d (ω d X V H : M.Domain) : Prop :=
  ∀ n, M.mem n ω → ∀ D, Ep_space_d d n D → ∀ U, M.mem U X → ∀ T, M.mem T V →
    ∃ q, M.mem q X ∧ ∀ W, M.TransitiveSet W → Rd_closed_d W → M.MemberSubset W X → M.mem q W →
      ∀ G, Ra_cut_d H W G → Eg_decide_d n D U T W G

variable (hw : M.IsOmega ω) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (bd : M.MemberSubset β d') (trace : Eg_trace_d ω d β X j F)
include hw emb crit bd trace

theoremₛ Eg_trace_d.complement_l (src : Eg_source_d ω d X) (nw : M.mem n ω)
    (sp : Ep_space_d d n D) (inj : Co_inj0_d n β a) (xx : M.mem x X) (yx : M.mem y X)
    (sub : M.MemberSubset x D) (diff : Rd_fun_d .diff D x D y) :
    Eg_hit_d F a x ↔ ¬ Eg_hit_d F a y := by
  obtain_dep ⟨Q,Q',_,space,qq,power⟩ := src.spaces_l Z hw emb crit.image nw
  have same := Z.1.eq_of_same_members D Q fun u => (sp u).trans (space u).symm
  subst D
  obtain_dep ⟨x',_,xj⟩ := emb.inject.1.2.2 x xx
  obtain_dep ⟨y',_,yj⟩ := emb.inject.1.2.2 y yx
  have neg : Rd_fun_d .diff Q x Q y := diff
  have test : Rd_fun_d .diff Q' x' Q' y' := by
    transferₛ from neg via emb.delta using [qq,xj,qq,yj,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l
  have aq := (power a).mpr (inj.1.mono_target_l bd)
  have read {t t'} (tx : M.mem t X) (tt : Rd_entry_d t t' j) (small : M.MemberSubset t Q) :
      Eg_hit_d F a t ↔ M.mem a t' := by
    refine (trace n nw a inj t tx).trans ⟨?_,fun h => ⟨fun u ut => (space u).mp (small _ ut),t',tt,h⟩⟩
    rintro ⟨_,v,tv,av⟩
    exact emb.inject.1.1.2 _ _ _ tv tt ▸ av
  have ys : M.MemberSubset y Q := fun u h => ((neg u).mp h).1
  rw [read xx xj sub,read yx yj ys]
  exact Classical.not_not.symm.trans (not_congr ((test a).trans (and_iff_right aq))).symm

theoremₛ Eg_active_d.ready_l (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (ht : Ra_height_d β X) (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y)
    (same : Ra_agree_d χ X Y) (cb : M.mem χ β)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V) (hv : Ra_height_d b V)
    (bb : M.mem b β) (agree : Ra_agree_d d V X) (act : Eg_active_d ω A X d b χ β F H) :
    Eg_ready_d ω d X V H := by
  intro n nw D sp U ux T tv
  have tx := ja_value_trans_l K lx
  have cx := (ja_value_closed_l K lim.1 lx).1
  have src := ja_generated_source_l Z hw lim.1 lx crit.source
  obtain_dep ⟨ξ,L,ib,l'v,li,dl,tl⟩ := ja_layer_pair_l Z lb lv hv agree.index tv
  obtain_dep ⟨P,px,piece⟩ := trace.piece_l Z emb crit hw lim lx oy ly same same.index
    (lim.1.transitive _ cb) agree.sub agree.small l'v
  obtain_dep ⟨γ,Q,gb,_,lg,pq,uq⟩ := ja_layer_pair_l Z lim lx ht px ux
  have ix := ((ht ξ).mp (lim.1.transitive b bb _ ib)).1
  have gx := ((ht γ).mp gb).1
  obtain_dep ⟨q,key⟩ := rd_quad_exists_l k ξ γ U T
  refine ⟨q,key.closed_l k cx ix gx ux (agree.sub _ tv),?_⟩
  intro W tw cw wx qw G cut z zu oz a au inj
  obtain ⟨iw,gw,uw,tW⟩ := key.mem_l tw qw
  have li' := li
  have lg' := lg
  obtain_dep ⟨_,_,ll,hi⟩ := li'
  obtain_dep ⟨_,_,lq,hg⟩ := lg'
  have di := (hi d).mpr ⟨dl,crit.ordinal⟩
  have zg := (hg z).mpr ⟨ja_value_trans_l K lq U uq z zu,oz⟩
  have ag := eg_support_mono_l k inj ((lim.1.mem gb).transitive z zg)
  have ab := eg_support_mono_l k ag (lim.1.transitive γ gb)
  have read x (xt : M.mem x T) (xd : M.MemberSubset x D) : Eg_yes_d W G a x ↔ Eg_hit_d F a x := by
    refine ⟨fun h => act.positive_l k tx (h.mono_l wx cut),fun hit => ?_⟩
    exact act.certify_l Z tx wx cw cut iw gw (tw U uw a au) (tw T tW x xt)
      ⟨di,ib,gb,L,Q,P,li,lg,piece,pq,ja_value_trans_l K ll T tl x xt,
        ⟨n,nw,ag,fun s h => (sp s).mp (xd _ h)⟩,hit⟩
  intro x xt y yt xd diff
  exact (read x xt xd).trans ((trace.complement_l Z hw emb crit bd src nw sp ab
    (wx _ (tw T tW _ xt)) (wx _ (tw T tW _ yt)) xd diff).trans
      (not_congr (read y yt (fun s h => ((diff s).mp h).1))).symm)

end YesMetaZFC.SetTheory.LargeCardinal
