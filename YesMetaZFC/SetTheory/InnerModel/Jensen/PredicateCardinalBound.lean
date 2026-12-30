import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection

/-! # 共尾像中的基数有常值基数上界

把商中序数放入一个传递像界，再取该界的序数部分。
若旧序数能压到更小的基数，则对像单射取限制，仍得到商中基数的上界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
/-- 非基数序数能在同一个层中注入某个严格较小的内部基数。 -/
theoremₛ ja_compress_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ox : M.IsOrdinal ξ) (xx : M.mem ξ X) (no : ¬ Ra_card_d ξ X) :
    ∃ c, Ra_card_d c X ∧ M.mem c ξ ∧ Ra_number_d c X ξ := by
  obtainₛ D,read := ⟪c ∈ ξ | Ra_number_d(c,X,ξ)⟫
  have ne : ∃ c, M.mem c D := by
    apply Classical.byContradiction
    intro h
    exact no ⟨xx,ox,fun i hi num => h ⟨i,(read i).mpr ⟨hi,num⟩⟩⟩
  haveₛ⟨c,cd,min⟩ := KP.mem_minimal_exists_d k ne
  obtain ⟨cx,num⟩ := (read c).mp cd
  have tx := ja_value_trans_l K lx
  have co := tx _ xx _ cx
  refine ⟨c,⟨co,ox.mem cx,?_⟩,cx,num⟩
  rintro i ic ⟨g,gx,gi⟩
  haveₛ⟨f,fx,fi⟩ := num
  haveₛ⟨h,hx,hi⟩ := ja_comp_inj_l via [tx _ co _ ic, (co_inj0_iff_l k).mp fi, (co_inj0_iff_l k).mp gi]
  exact min i ((read i).mpr ⟨ox.transitive c cx _ ic,h,hx,(co_inj0_iff_l k).mpr hi⟩) ic

include Z in
theoremₛ ja_cardinal_of_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ox : M.IsOrdinal ξ) (xx : M.mem ξ X) :
    ∃ c, Ra_card_d c X ∧ (ξ = c ∨ Ra_number_d c X ξ) := by
  by_cases yes : Ra_card_d ξ X
  · exact ⟨ξ,yes,.inl rfl⟩
  haveₛ⟨c,cc,_,num⟩ := ja_compress_l Z oa lx ox xx yes
  exact ⟨c,cc,.inr num⟩

include Z in
/-- ξ 以内出现的任一真基数都不超过 ξ 的内部基数。 -/
theoremₛ Ra_card_d.below_number_l (lev : Ra_level_d A X) (ox)
    (cc : Ra_card_d c X) (num : ξ = c ∨ Ra_number_d c X ξ)
    (gx : M.mem γ ξ) (card : Ra_card_d γ X) : γ = c ∨ M.mem γ c := by
  rcases num with rfl | ⟨f,fx,inj⟩
  · exact .inr gx
  rcases KP.ordinal_trichotomy_l k card.2.1 cc.2.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  haveₛ⟨_,oa,lx⟩ := lev
  haveₛ⟨h,hx,hi⟩ := ja_restrict_injection_l Z oa lx fx card.1 cc.1
    ((co_inj0_iff_l k).mp inj) (ox.transitive _ gx)
  exact (card.2.2 c gt ⟨h,hx,(co_inj0_iff_l k).mpr hi⟩).elim

structure Ra_card_bound_d (X x T ξ c : M.Domain) : Prop where
  contains : M.mem x T
  transitive : M.TransitiveSet T
  height : Ra_height_d ξ T
  ordinal : M.IsOrdinal ξ
  card : Ra_card_d c X
  number : ξ = c ∨ Ra_number_d c X ξ

include Z in
theoremₛ Ra_card_bound_d.bound_l (lev)
    (h : Ra_card_bound_d X x T ξ c) (gx : M.mem γ x) (card) :
    γ = c ∨ M.mem γ c :=
  Ra_card_d.below_number_l Z lev h.ordinal h.card h.number
    ((h.height γ).mpr ⟨h.transitive _ h.contains _ gx,card.2.1⟩) card

variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
include Z oa lx

theoremₛ ja_card_bound_l (xx : M.mem x X) :
    ∃ T ξ c, M.mem T X ∧ M.mem ξ X ∧ Ra_card_bound_d X x T ξ c := by
  haveₛ⟨T,tx,tr,xt⟩ := ja_transitive_enclosure_l Z lx xx
  haveₛ⟨ξ,ux,ht⟩ := ja_ordinal_part_l Z oa lx tx
  have ox := KP.ordinal_of_transitive_l k (A := ξ)
    (fun i h v vi => (ht v).mpr ⟨tr i ((ht i).mp h).1 v vi,((ht i).mp h).2.mem vi⟩)
    (fun i h => ((ht i).mp h).2)
  balance via [ja_cardinal_of_l Z oa lx ox ux]

variable (map : Ra_delta_map_d k X U j) (co : Ra_cofinal_d U j)
include map co

omit oa lx in
theoremₛ Ra_card_bound_d.image_l (tx : M.TransitiveSet X)
    (xy : Rd_entry_d x y j) (td : Rd_entry_d T D j) (eq : Rd_entry_d ξ η j)
    (ct : Rd_entry_d c t j) (h : Ra_card_bound_d X x T ξ c) : Ra_card_bound_d U y D η t := by
  refine ⟨?_,?_,map.height_l k eq td h.height,?_,map.card_l Z tx co ct h.card,?_⟩
  · transferₛ from h.contains via map.delta using [xy,td] reading Formula.satisfies_mem_iff
  · transferₛ from h.transitive via map.delta using [td] reading Formula.satisfies_isTransitive_iff
  · transferₛ from h.ordinal via map.delta using [eq,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  · rcases h.number with rfl | ⟨f,fx,inj⟩
    · exact .inl (map.inject.1.1.2 _ _ _ eq ct)
    haveₛ⟨g,gu,fg⟩ := map.inject.1.2.2 f fx
    refine .inr ⟨g,gu,?_⟩
    transferₛ from inj via map.delta using [eq,ct,fg,co_inj0_delta_l] reading co_inj0_sat_l

theoremₛ Ra_delta_map_d.card_bound_l (hw : M.IsOmega ω) (tu : M.TransitiveSet U)
    (card : Ra_card_d γ U) : ∃ c t, Ra_card_d c X ∧ Rd_entry_d c t j ∧ (γ = t ∨ M.mem γ t) := by
  haveₛ⟨x,y,xy,gy⟩ := co γ card.1
  haveₛ⟨T,ξ,c,tx,xx,h⟩ := ja_card_bound_l Z oa lx (map.inject.1.input_mem_of_pairMember xy)
  haveₛ⟨D,_,td⟩ := map.inject.1.2.2 T tx
  haveₛ⟨η,_,eq⟩ := map.inject.1.2.2 ξ xx
  haveₛ⟨t,_,ct⟩ := map.inject.1.2.2 c h.card.1
  have target := h.image_l Z map co (ja_value_trans_l K lx) xy td eq ct
  haveₛ⟨_,_,_,_,lev,_⟩ := map.passive_l Z hw oa lx tu co ⟨ξ,xx⟩
  exact ⟨c,t,h.card,ct,target.bound_l Z lev gy card⟩

end YesMetaZFC.SetTheory.InnerModel
