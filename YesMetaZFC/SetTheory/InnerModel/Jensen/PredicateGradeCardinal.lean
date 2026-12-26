import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumEquality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureRecoding

/-! # 纯理论投射的内部基数性和所在初段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R γ f g i A V n t h D p v α β B s U W ρ : M.Domain}
variable {τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R)
    (lev : Rth_level_d k ω c X θ n D ρ) (wr : M.mem ω ρ)
include Z hw oa lx ht hs lev wr

/-- 若投射已落在一个内部早层里，任何压向更小序数的单射
都会把投射处的缺失理论重新编码到一张已有的表中。 -/
theoremₛ Rth_level_d.card_l (ob : M.IsOrdinal β) (lv : Ja_value_d A β V)
    (vx : M.mem V X) (rv : M.mem ρ V) : Ra_card_d ρ X := by
  have tr := ja_value_trans_l K lx
  have tv := ja_value_trans_l K lv
  have ot := (ht.nonempty_limit_l Z oa lx vx).1
  have pr := lev.unfold_l.2.1
  have ord := pr.ordinal_l ot
  have rx := tr _ vx _ rv
  have rt := (ht ρ).mpr ⟨rx,ord⟩
  have miss : ¬ Rth_full_d X D ρ := by
    rcases pr.1 with eq | h
    · exact (KP.mem_irrefl_d k θ (eq ▸ rt)).elim
    exact h.2
  refine ⟨rx,ord,fun i ir => ?_⟩
  rintro ⟨f,fx,inj⟩
  haveₛ⟨s,_,step⟩ := KP.ordinal_successor_l k ord
  have sx := rd_succ_closed_l k (ja_value_closed_l K oa lx).1 rx step
  have wx := tr _ rx _ wr
  haveₛ⟨g,gx,down⟩ := ja_room_l Z hw oa lx step sx (ord.transitive _ wr) wx
  haveₛ⟨h,hx,code⟩ := ja_comp_inj_l Z oa lx sx rx (tr _ rx _ ir) gx fx down ((co_inj0_iff_l k).mp inj)
  apply miss
  intro p px
  haveₛ⟨t,tab⟩ := lev.table_l Z hw ρ p
  have tx := tab.recoded_l Z hw ot (fun _ h => ((ht _).mp h).1) lev oa lx hs ob lv vx wx
    (ja_nat_subset_l Z hw lv rv) rv (tv _ rv _ ir) step hx code px (pr.2 _ ir)
  exact ⟨t,tx,(lev.entry_l Z hw ot).mpr ⟨rt,px,tx,tab⟩⟩

/-- 第一投射层是极限层。在它以下的高次投射是内部基数，
故其对应的宏层号同样是极限序数。 -/
theoremₛ Rth_level_d.initial_l (cl : Ra_closed_d B X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (first : Ra_pr1_d k ω c X τ) (sub : M.MemberSubset ρ τ) :
    (ρ = θ ∨ Ra_card_d ρ X) ∧ ∃ β V, M.IsLimitOrdinal β ∧ Ja_value_d A β V ∧ Ra_height_d ρ V ∧ M.MemberSubset V X := by
  have wt := sub _ wr
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,pr,low⟩ := ra_pr1_exists_l Z hw hs tr
  have tx : M.MemberSubset τ X := pr.unique_l k first ▸ low
  haveₛ⟨γ,W,og,ga,wx,_,lw,high⟩ := ja_pr1_layer_l Z hw oa lx tx first
  have lim := first.limit_index_l Z hw oa lx hs cl old wt og lw high ga
  have ord := lev.unfold_l.2.1.ordinal_l (ht.nonempty_limit_l Z oa lx (tx _ wt)).1
  rcases KP.ordinal_trichotomy_l k ord first.1 with eq | lt | gt
  · refine ⟨?_,γ,W,lim,lw,eq.symm ▸ high,wx⟩
    rcases lev.unfold_l.2.1.1 with top | ⟨rt,_⟩
    · exact .inl top
    subst ρ
    exact .inr (first.card_l Z hw oa lx hs cl ((ht _).mp rt).1)
  · haveₛ⟨i,ig,U,lu,ru⟩ := (ja_limit_l K lim lw _).mp ((high _).mp lt).1
    have card := lev.card_l Z hw oa lx ht hs wr (og.mem ig) lu (wx _ (ja_value_mem_l K ig lu lw)) ru
    haveₛ⟨β,V,ba,lb,lv,hv⟩ := card.level_l Z hw oa lx wr
    exact ⟨.inr card,β,V,lb,lv,hv,ja_value_mono_l K (oa.transitive _ ba) lv lx⟩
  exact (KP.mem_irrefl_d k τ (sub _ gt)).elim

end YesMetaZFC.SetTheory.InnerModel
