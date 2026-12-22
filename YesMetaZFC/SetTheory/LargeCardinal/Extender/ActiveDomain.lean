import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveDecisionImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 共尾像的精确测试域

将临界点的内部后继 b 以下各层的像取并。所得目标层包含每个有限幂。
一次询问与其相对补集至多有一个得到肯定回答，并且有回答恰好等价于
被测集合属于这份并。这里不要求目标上的活动码已经是完整的扩张子。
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
set_predicate Eg_domain_d / eg_domain_m (ω d X H W) in M using l,l.1 :=
  ⟪∀ n ∈ ω, ∀ D, Ep_space_d(d,n,D) → D ∈ W ∧
    ∀ z ∈ X, KP.ord0_sat_l(z) → ∀ a, Co_inj0_d(n,z,a) → ∀ x y, x ⊆ D →
      rd_graph_sat_l[Rd_sym.diff] (D,x,D,y) →
        ((Eg_yes_d(X,H,a,x) ∨ Eg_yes_d(X,H,a,y)) ↔ x ∈ W) ∧
        ¬ (Eg_yes_d(X,H,a,x) ∧ Eg_yes_d(X,H,a,y))⟫

theoremₛ eg_complement_back_l (xd : M.MemberSubset x D) (diff : Rd_fun_d .diff D x D y) :
    Rd_fun_d .diff D y D x := by
  intro z
  exact ⟨fun h => ⟨xd z h,fun g => ((diff z).mp g).2 h⟩,
    fun h => Classical.byContradiction fun g => h.2 ((diff z).mpr ⟨h.1,g⟩)⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V) (vx : M.mem V X) (dv : M.mem d V)
    (map : Ra_delta_map_d k X X' j₀) (pass : Ra_fin_map_d k X A X' A' j₀)
    (bb : Rd_entry_d b b' j₀) (dd : Rd_entry_d d d₀ j₀)
    (low : Ra_image_union_d j₀ V W)
include hw lim lx lb lv vx dv map pass bb dd low

private theoremₛ eg_power_image_l (nw : M.mem n ω) (sp : Ep_space_d d₀ n D') :
    M.mem D' W ∧ ∃ D, Ep_space_d d n D ∧ Rd_entry_d D D' j₀ := by
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨V',_,vv⟩ := map.inject.1.2.2 V vx
  obtain_dep ⟨_,_,_,hist,_⟩ := map.history_l Z pass (ja_value_trans_l K lx)
      (ja_value_closed_l K lim.1 lx) lb.1 lv bb vv
  have level := (ra_history_sound_l Z hist).1
  have dv' := (pass.member dd vv).mp dv
  obtain_dep ⟨D,Dv,pow⟩ := ja_finite_space_l Z hw lb.1 lv dv nw
  have src : Ep_space_d d n D := fun u => (pow u).trans ⟨fn0_of_function_l k,fn0_function_l k⟩
  have nn := map.natural_l Z hw tx nw (tx V vx _ (ja_nat_subset_l Z hw lv dv _ nw))
  obtain_dep ⟨Q,_,dq⟩ := map.inject.1.2.2 D (tx V vx _ Dv)
  have a : Eg_power_d V d n D := fun u _ => src u
  have bnd : Eg_power_d V' d₀ n Q := by
    transferₛ from a via map.delta using [vv,dd,nn,dq,eg_power_delta_l] reading eg_power_sat_l
  have target := bnd.space_l Z hw hist.1 level dv' nw ((pass.member dq vv).mp Dv)
  obtain rfl := Z.1.eq_of_same_members Q D' fun u => (target u).trans (sp u).symm
  obtain_dep ⟨T,tv,_,dt⟩ := ja_transitive_enclosure_l Z lv Dv
  obtain_dep ⟨U,_,tu⟩ := map.inject.1.2.2 T (tx V vx _ tv)
  exact ⟨(low _).mpr ⟨T,tv,U,tu,(pass.member dq tu).mp dt⟩,D,src,dq⟩

variable (tz : M.TransitiveSet X') (co : Ra_cofinal_d X' j₀) (cl : Ra_closed_d H X)
    (fin : Ra_fin_map_d k X H X' H' j₀) (sub : M.MemberSubset H' X')
    (bound : Eg_limited_d X H V) (ready : Eg_ready_d ω d X V H)
include tz co cl fin sub bound ready

theoremₛ Eg_ready_d.domain_l (cw : Rd_closed_d W) : Eg_domain_d ω d₀ X' H' W := by
  have tx := ja_value_trans_l K lx
  have vz := tx V vx
  have cz := (map.closed_l Z lim.1 lx tz co cl fin).1
  intro n nw D' sp
  obtain_dep ⟨dw,D,source,ds⟩ := eg_power_image_l Z hw lim lx lb lv vx dv map pass bb dd low nw sp
  have nn := map.natural_l Z hw tx nw (vz _ (ja_nat_subset_l Z hw lv dv _ nw))
  refine ⟨dw,?_⟩
  intro z zz oz a inj x y xd diff
  have az := rd_finite_seq_mem_l Z hw cz zz nw (fn0_function_l k (inj.1.mono_target_l (tz z zz)))
  have high {t} (yes : Eg_yes_d X' H' a t) : M.mem t W :=
    (low t).mpr (bound.upper_l Z lim.1 lx map co cl fin vz sub yes)
  have test (xw : M.mem x W) : Eg_yes_d X' H' a x ↔ ¬ Eg_yes_d X' H' a y := by
    have yw := cw .diff D' x D' dw xw dw y diff
    obtain_dep ⟨T,U,tv,tu,xt,yt⟩ := low.pair_l Z map pass lx lv vx cw xw yw
    exact ready.image_l Z lim lx tz map co cl fin sub nw nn source ds tv tu xt yt zz oz az inj xd diff
  refine ⟨⟨fun h => h.elim high (fun g => cw .diff D' y D' dw (high g) dw x (eg_complement_back_l xd diff)),?_⟩,
    fun ⟨u,v⟩ => (test (high u)).mp u v⟩
  intro xw
  exact (Classical.em (Eg_yes_d X' H' a y)).elim Or.inr (fun h => .inl ((test xw).mpr h))

end YesMetaZFC.SetTheory.LargeCardinal
