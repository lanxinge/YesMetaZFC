import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Action
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Valuation

/-! # 任意正次数商上的序数界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P i x a b r h H F q p v B : M.Domain}
variable {J L Q U G σ τ K : M.Domain}

/-- 低于作用次数的序数界。内部序数取常值像，满高度则取目标的满高度。
任一名字是否落在此界以下由同一个正测试判定。 -/
structure Eu_image_d (ω X Y d L F J j σ τ : M.Domain) : Prop where
  ordinal : M.IsOrdinal τ
  sub : M.MemberSubset τ Y
  value : Rd_entry_d σ τ j ∨ (Ra_height_d σ X ∧ Ra_height_d τ Y)
  read : ∀ p a, Rd_entry_d p a J → (M.mem a τ ↔
    Ew_big_d ω d L F (fun e => ∀ i, Ew_value_d d L p e i → M.mem i σ))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

theoremₛ Eu_action_d.ordinal_image_l (os : M.IsOrdinal σ) (sx : M.MemberSubset σ X) :
    ∃ τ, Eu_image_d ω X Y d L F J j σ τ := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  have tx := ja_value_trans_l K lx
  have ty := uq.collapse.transitive
  by_cases inside : M.mem σ X
  · haveₛ⟨τ,sy,st⟩ := act.elementary.inject.1.2.2 _ inside
    have ord := ((act.elementary.s0_l I).ordinal_l k uq.source.model uq.target tx ty st).mp os
    haveₛ⟨q,qt,cq⟩ := act.diagonal st
    have sep := uq.source.separates_l Z uq.measures oa lx old
    have node := (uq.raw.node _).mp (uq.collapse.function.bound_l qt).1
    refine ⟨τ,ord,ty _ sy,.inl st,fun p a pa => ?_⟩
    rw [uq.raw.member_l Z hw uq.measures sep uq.collapse pa qt,ew_cmp_iff_l]
    exact ⟨fun g => g.mono_l fun e fe h i pi => h i σ pi (cq e fe),
      fun g => g.mono_l fun e fe h i r pi qr => node.unique_l k fe (cq e fe) qr ▸ h _ pi⟩
  have src : Ra_height_d σ X := by
    intro i
    refine ⟨fun h => ⟨sx _ h,os.mem h⟩,?_⟩
    rintro ⟨ix,oi⟩
    rcases KP.ordinal_trichotomy_l k oi os with rfl | lt | gt
    · exact (inside ix).elim
    · exact lt
    exact (inside (tx _ ix _ gt)).elim
  haveₛ⟨τ,ot,dst⟩ := KP.ordinal_part_l k ty
  refine ⟨τ,ot,fun _ h => ((dst _).mp h).1,.inr ⟨src,dst⟩,fun p a pa => ?_⟩
  have node := (uq.raw.node p).mp (uq.collapse.function.bound_l pa).1
  have ay := (uq.collapse.function.bound_l pa).2
  have ord : M.IsOrdinal a ↔ Eu_true_d ω d L F (l := 1) (fun _ => p)
      (fun v => M.IsOrdinal (v 0)) :=
    uq.read_l Z (v := fun _ => a) (fun _ => pa) (KP.ord0_m .newest)
      (KP.ord0_delta_l _) (by closedₛ) (Φ := fun v => M.IsOrdinal (v 0)) (fun _ => KP.ord0_sat_l k ..)
  refine ((dst a).trans (and_iff_right ay)).trans (ord.trans ⟨?_,?_⟩)
  · intro large
    refine Ew_big_d.mono_l large fun e fe h i pi => (src i).mpr ⟨?_,h (fun _ => i) (fun _ => pi)⟩
    haveₛ⟨x,xx,_,eq⟩ := node.value_l k fe
    exact eq _ pi ▸ xx
  intro large
  exact large.mono_l fun _ _ h v read => os.mem (h _ (read 0))

end YesMetaZFC.SetTheory.LargeCardinal
