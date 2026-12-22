import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedCover
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAgreementPreimage
import YesMetaZFC.Model.SetTheory.LevyReflection.Pair
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMapTrace

/-! # 共尾以后同时对高低两层取可数壳

高层捕获可数族全枚举，故每个目标点都有单点名字。低层捕获共尾的旧层，
故低图也共尾。两张图来自同一壳，并保留指定的可数批高参数。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

structure Ew_sample_d (l : M.Models KP) (ω A X V d U P L Q δ j r : M.Domain) : Prop where
  level : Ra_level_d P U
  low_level : Ra_level_d Q L
  small : M.CardinalLessOrEqual (kp_pair_l l) U ω
  small_low : M.CardinalLessOrEqual (kp_pair_l l) L ω
  agree : Ra_agree_d δ L U
  map : Ra_delta_map_d l U X j
  passive : Ra_fin_map_d l U P X A j
  cofinal : Ra_cofinal_d X j
  hull : Eg_hull_d ω U j δ d X
  low_map : Ra_delta_map_d l L V r
  low_cofinal : Ra_cofinal_d V r
  low_index : Rd_entry_d δ d r
  restriction : M.IsRestrictionOf (kp_pair_l l) r j L

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include hw ld lb lv ht db num cut

theoremₛ eg_sample_l (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (cf : M.IsCofinality I ω b) (small : M.CardinalLessOrEqual I E ω) (ex : M.MemberSubset E X) :
    ∃ U P L Q δ j h, Ew_sample_d k ω A X V d U P L Q δ j h ∧
      ∀ y, M.mem y E → ∃ x, Rd_entry_d x y j := by
  have agree := cut.agree_l Z hw lb lv ht db num
  have tx := ja_value_trans_l K cut.level
  have tv := ja_value_trans_l K lv
  obtain_dep ⟨F,cover⟩ := gen.countable_cover_l Z hw ld lb lv ht db num cut rv (ZFC.dc_l I C hw) cf
  obtain_dep ⟨T,tv',ts,all⟩ := ja_countable_layers_l Z hw lv cf
  obtainₛ B,union := ⟪F ∪ T⟫
  obtainₛ D,extra := ⟪E ∪ B⟫
  have count := ZF.countable_union_two_l I Z hw small (ZF.countable_union_two_l I Z hw cover.small ts union) extra
  obtain_dep ⟨P',high⟩ := ra_cut_exists_l k A X
  obtain_dep ⟨Q',low⟩ := ra_cut_exists_l k A V
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtain_dep ⟨N,π,U,P,L,Q,L',δ,j,h,m,_,hit,_,pair⟩ :=
    ZFC.lr_pair_l C hw inf count [] tx (fun _ t => (high.1 _ t).1) tv (fun _ t => (low.1 _ t).1)
      agree.sub (fun _ t => t) agree.index
  obtain rfl := m.inj_l pair.second pair.segment
  have a := lr_agree_l Z hw m pair.first pair.second pair.point agree
  have big := spred_s1_of_emb_l I Z hw pair.left
  have old := spred_s1_of_emb_l I Z hw pair.right
  have upper := spred_sigma1_condensation_l I Z hw pair.left_trans cut.ordinal
    (ja_value_trace_l K cut.ordinal cut.level high) big
  have lower := spred_sigma1_condensation_l I Z hw pair.right_trans lb.1 (ja_value_trace_l K lb.1 lv low) old
  have map := big.bounded_l k pair.left_trans tx
  have pass : Ra_fin_map_d k U P X A j := by
    obtain_dep ⟨_,_,_,_,s,t,f⟩ := big
    exact (f.s0_l.fin_map_l k s t pair.left_trans tx).congr_l Z pair.left_trans tx
      (fun _ _ => Iff.rfl) (fun x xx => ⟨fun z => (high.1 _ z).2,high.2 _ xx⟩)
  have back y (yd : M.mem y D) (yx : M.mem y X) : ∃ x, Rd_entry_d x y j := by
    obtain_dep ⟨x,xy⟩ := hit y yd
    exact ⟨x,(pair.left_restriction.2 x y).mpr ⟨(m.mem_l Z hw xy pair.first).mpr yx,xy⟩⟩
  obtain_dep ⟨α,oa,lu⟩ := upper
  obtain ⟨co,hull⟩ := eg_cover_l Z hw oa lu map pair.marked tx
    (ja_value_closed_l K cut.ordinal cut.level).1 cover (fun f hf =>
      back f ((extra f).mpr (.inr ((union f).mpr (.inl hf)))) (cover.row f hf).1)
  have cof : Ra_cofinal_d V h := by
    intro y yv
    obtain_dep ⟨t,ht,yt⟩ := all y yv
    obtain_dep ⟨x,xt⟩ := hit t ((extra t).mpr (.inr ((union t).mpr (.inr ht))))
    exact ⟨x,t,(pair.right_restriction.2 x t).mpr ⟨(m.mem_l Z hw xt pair.second).mpr (tv' _ ht),xt⟩,yt⟩
  have res : M.IsRestrictionOf I h j L := by
    refine ⟨pair.right_restriction.1,fun x y => (pair.right_restriction.2 x y).trans ?_⟩
    exact ⟨fun p => ⟨p.1,(pair.left_restriction.2 _ _).mpr ⟨a.sub _ p.1,p.2⟩⟩,
      fun p => ⟨p.1,((pair.left_restriction.2 _ _).mp p.2).2⟩⟩
  exact ⟨U,P,L,Q,δ,j,h,⟨⟨α,oa,lu⟩,lower,pair.left_size,pair.right_size,a,map,pass,co,hull,
    old.bounded_l k pair.right_trans tv,cof,(res.2 _ _).mpr ⟨a.index,pair.marked⟩,res⟩,
    fun y h => back y ((extra y).mpr (.inl h)) (ex y h)⟩

end YesMetaZFC.SetTheory.LargeCardinal
