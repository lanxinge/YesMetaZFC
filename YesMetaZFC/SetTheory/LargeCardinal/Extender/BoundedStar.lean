import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameLegality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightImage

/-! # 有界窗口上的活动行

一份片段核对完整性，另一份核对实际询问。
以层级历史定位两个被动初段，以它们的真实序数截面核对高度。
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
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W G ξ : M.Domain}

variable (l₀ : M.Models KP) in
set_predicate Eg_stage_d / eg_stage_m (s G ξ T) in M using l₀,l₀.1 :=
  ⟪Ra_height_part_d(ξ,T) ∧ ∃ r ∈ s, rd_entry0_sat_l(r,T,G)⟫

theoremₛ eg_stage_delta_l {l₀} (s G ξ T : Term l₀) : (eg_stage_m s G ξ T).IsDelta0 :=
  .conj (ra_height_part_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))

variable (l₀ : M.Models KP) in
set_predicate Eg_slice_d / eg_slice_m (ω d b W s G U R S ξ γ a x) in M using l₀,l₀.1 :=
  ⟪d ∈ ξ ∧ ξ ∈ b ∧ KP.ord0_sat_l(γ) ∧
    ∃ T ∈ W, ∃ Q ∈ W, ∃ P ∈ Q, Eg_stage_d(s,G,ξ,T) ∧ Eg_stage_d(s,G,γ,Q) ∧
      T ⊆ U ∧ Eg_clip_d(T,R,P) ∧ x ∈ T ∧ Eg_valid_d(ω,d,γ,a,x) ∧ rd_entry0_sat_l(a,x,S)⟫

theoremₛ eg_slice_delta_l {l₀} (ω d b W s G U R S ξ γ a x : Term l₀) :
    (eg_slice_m ω d b W s G U R S ξ γ a x).IsDelta0 :=
  .conj (.mem ..) <| .conj (.mem ..) <| .conj (KP.ord0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (eg_stage_delta_l ..) <|
      .conj (eg_stage_delta_l ..) <| .conj (.atom ..) <| .conj (eg_clip_delta_l ..) <|
        .conj (.mem ..) <| .conj (.existsMem _ <| .conj (co_inj0_delta_l ..)
          (.forallMem _ (fn0_delta_l ..))) (rd_entry0_delta_l ..)

include Z in
theoremₛ eg_stage_iff_l (hist : Ra_history_d A s W G) (tw : M.mem T W) :
    Eg_stage_d s G ξ T ↔ Ra_layer_d A ξ T := by
  obtain ⟨lw,read⟩ := ra_history_sound_l Z hist
  constructor
  · rintro ⟨part,r,rs,rt⟩
    exact ⟨r,hist.1.mem rs,read r T rt,ra_height_part_iff_l.mp part⟩
  · rintro ⟨r,or',lt,part⟩
    haveₛ rs := ra_level_lt_l via [K, hist.1]
    chaseₛ [hist.2.1] at r as ⟨B,_,rb⟩
    exact ⟨ra_height_part_iff_l.mpr part,r,rs,ja_value_unique_l K (read r B rb) lt ▸ rb⟩

include Z in
/-- 若 U 就是窗口，所有候选层均已在其中。否则由片段出现高度排除更大的候选层。 -/
theoremₛ eg_slice_iff_l (ob : M.IsOrdinal β) (db : M.mem δ β) (bb : M.MemberSubset b β)
    (clip : ∀ z, M.mem z W → (M.mem z c ↔ M.mem z b))
    (hist) (ht : Ra_height_d δ W)
    (oi : M.IsOrdinal i) (lu : InnerModel.Ja_value_d A i U)
    (out : U = W ∨ ∀ T P, M.MemberSubset U T → Eg_piece_d ω χ F T P → ¬ M.mem P W)
    (left : Eg_piece_d ω χ F U R) (right : Eg_piece_d ω δ F U S)
    (iw : M.mem ξ W) (gw : M.mem γ W) :
    Eg_slice_d ω d c W s G U R S ξ γ a x ↔ Eg_star_d ω A A d b χ β F ξ γ a x := by
  have bound := clip ξ iw
  have od := ob.mem db
  have lw := (ra_history_sound_l Z hist).1
  have frame : Ra_layer_d A δ W := ⟨s,hist.1,lw,ht⟩
  constructor
  · rintro ⟨di,ib,og,T,tw,Q,qw,P,pq,hi,hg,sub,clip,xt,⟨n,nw,inj,ar⟩,hit⟩
    have gd := (ht γ).mpr ⟨gw,og⟩
    have wide := eg_support_mono_l k inj (od.transitive γ gd)
    exact ⟨di,bound.mp ib,ob.transitive _ db _ gd,T,Q,P,(eg_stage_iff_l Z hist tw).mp hi,
      (eg_stage_iff_l Z hist qw).mp hg,(left.clip_l sub).mpr clip,pq,xt,⟨n,nw,inj,ar⟩,
      (right.entry_l k nw wide (sub x xt)).mp hit⟩
  · rintro ⟨di,ib,gb,T,Q,P,lt,lq,piece,pq,xt,⟨n,nw,inj,ar⟩,hit⟩
    have gd := (ht γ).mpr ⟨gw,ob.mem gb⟩
    haveₛ tw := lt.mem_l via [(ht ξ).mpr ⟨iw,ob.mem (bb _ ib)⟩]
    haveₛ qw := lq.mem_l via []
    have pw := ja_value_trans_l K lw _ qw _ pq
    have sub : M.MemberSubset T U := by
      rcases out with rfl | out
      · exact ja_value_trans_l K lw _ tw
      haveₛ⟨r,or',tr,_⟩ := lt
      rcases KP.ordinal_trichotomy_l k or' oi with eq | lt | gt
      · subst r
        exact (out T P (ja_value_unique_l K lu tr ▸ fun _ h => h) piece pw).elim
      · exact ja_value_mono_l K (oi.transitive r lt) tr lu
      · exact (out T P (ja_value_mono_l K (or'.transitive i gt) lu tr) piece pw).elim
    have wide := eg_support_mono_l k inj (od.transitive γ gd)
    exact ⟨di,bound.mpr ib,ob.mem gb,T,tw,Q,qw,P,pq,(eg_stage_iff_l Z hist tw).mpr lt,
      (eg_stage_iff_l Z hist qw).mpr lq,sub,(left.clip_l sub).mp piece,xt,⟨n,nw,inj,ar⟩,
      (right.entry_l k nw wide (sub x xt)).mpr hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
