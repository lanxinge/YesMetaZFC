import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.PairMissing
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.FixedRange
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageLocalization

/-! # 正次数作用下最早缺失对的精确取像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d g P y b r δ A V n z t h H D F : M.Domain}
variable {q p u v β m E B J L Q s U W G ζ ρ σ τ θ h' p' q' : M.Domain}
variable {K l ζ' : M.Domain}

/-- 高一行的两对最早缺失参数，最小性都在各自完整高度上判定。 -/
def Eu_pairs_d (l : M.Models KP) (ω d P L J j θ n A ρ β E τ D δ V h h' : M.Domain)
    (hs : Spred_d (kp_pair_l l) c X B R) (sy : Spred_d (kp_pair_l l) b Y U S) : Prop :=
  ∃ p ζ p' ζ', Rmp_first_d l ω θ D h p ζ ∧ Rmp_first_d l ω β V h' p' ζ' ∧
    M.IsLimitOrdinal ζ ∧ M.IsLimitOrdinal ζ' ∧ Rd_entry_d p p' j ∧ Ra_image_union_d j ζ ζ' ∧
    ∃ q', KPair_d M q' p' h' ∧ Eu_range_d l ω d j θ D δ h p ζ ζ' q' hs sy
      (.step θ n A ρ) (.step β n E τ) ∧
    (∀ r, M.MemberSubset r L → ∀ y, M.mem y Y → Rp_term_d ω r sy (.step β n E τ) q' y →
      ∃ s, Rd_entry_d s y J ∧ Eg_word_d ω P d r X s) ∧
    ∀ r W u, M.IsLimitOrdinal r → M.MemberSubset r d → Rp_param_d l ω β r W →
      Rp_solid_d V W h' → KPair_d M u W h' → ¬ Rp_gen_d ω r sy (.step β n E τ) u

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top

/-- 先在源中构造唯一的最早缺失对，再证明指定的两个像在目标中也最早。
真低界用弱可顺从性，等于投射时在目标内直接对角化。 -/
theoremₛ Eu_action_d.pair_of_rows_l (hy : Ra_height_d β Y)
    (layer : Rg_level_d k ω b Y β n E τ) {g : Ru_kind M} (prior : Rk_prev_d k ω b Y β E g)
    (row : Rth_next_d k ω c X θ A ρ D) (dst : Rth_next_d k ω b Y β E τ V)
    (lo : Rth_level_d k ω c X θ m D δ) (lev : Rth_level_d k ω b Y β m V σ)
    (keep : Eu_preserve_d ω d L F J A θ E)
    (up : Eu_next_d k ω c X b Y d j A ρ E τ h)
    (weak : Ew_weak_d d X Y) (hh : Rd_entry_d h h' j)
    (gen : Rp_gen_d ω ρ act.quot.source.model kind h) (names : Rp_gen_d ω τ act.quot.target g h') :
    Eu_pairs_d k ω d P L J j θ n A ρ β E τ D δ V h h' act.quot.source.model act.quot.target := by
  have uq := act.quot
  have hw := uq.source.omega
  have map := act.bounded_l Z
  have fn := map.inject.1
  have hx := fn.input_mem_of_pairMember hh
  have h'y := fn.output_mem_of_pairMember hh
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨⟨_,_,_,_,_,_,ob,ly⟩,cl⟩ := uq.level_l Z
  have ot := (top.height.nonempty_limit_l Z oa lx hx).1
  have oy := (hy.nonempty_limit_l Z ob ly h'y).1
  have rt := top.layer.theory.unfold_l.2.1.sub_l ot
  have tv := layer.theory.unfold_l.2.1.sub_l oy
  have or' := top.layer.theory.unfold_l.2.1.ordinal_l ot
  have ot' := layer.theory.unfold_l.2.1.ordinal_l oy
  have rx : M.MemberSubset ρ X := fun _ v => ((top.height _).mp (rt _ v)).1
  have wy := ((hy _).mp (tv _ layer.wide)).1
  haveₛ⟨p,ζ,first,lim,solid,_⟩ := top.prior.first_pair_l Z hw oa lx top.height
    uq.source.model uq.source.amenable top.layer row hx gen
  have ok := first.1
  have px := rd_finite_mem_l Z hw uq.source.amenable.1 hx ok.1.1.1
    (fun _ v => rx _ (ok.1.1.2.1 _ v))
  haveₛ⟨p',py,pp⟩ := fn.2.2 _ px
  have fin := (act.elementary.s0_l I).fin_map_l k uq.source.model uq.target
    (ja_value_trans_l K lx) uq.collapse.transitive
  haveₛ⟨ζ',lim',move,_⟩ := map.limit_image_l Z fin lim (fun _ t => rx _ (ok.1.2.2.2 _ t))
  have valid := act.valid_pair_l Z top up.image ok pp lim' move
  have strong := act.next_solid_l Z top.height hy row dst up hh pp ok solid
  have early t (tz : M.mem t ζ') (wt : M.MemberSubset ω t) : Rp_data_d V t p' h' :=
    act.next_earlier_l Z top.height hy row dst up hh pp lev first move tz wt
  have absent : ¬ Rp_data_d V ζ' p' h' := by
    rcases KP.ordinal_trichotomy_l k lim.1 or' with eq | lt | gt
    · subst ζ
      obtain rfl := Z.1.eq_of_same_members ζ' τ fun z => (move _).trans (up.image _).symm
      haveₛ⟨q,qy,key⟩ := cl.1.pair_l k py h'y
      exact prior.next_missing_l Z hw ob ly uq.target cl qy layer key dst names
    · exact act.next_missing_l Z row dst up hh pp weak first lim lt (rt _ lt) move
    exact (KP.mem_irrefl_d k _ (ok.1.2.2.2 _ gt)).elim
  have result := valid.first_l Z hw ob ly hy uq.target wy lev tv lim' absent strong early
  have full := first.height_l or'.transitive rt
  haveₛ⟨q,_,ph⟩ := uq.source.amenable.1.pair_l k px hx
  haveₛ⟨q',_,qq,key⟩ := act.pair_image_l Z pp hh ph
  have pres := act.next_terms_l Z top layer.theory keep up.image
  have range := act.fixed_range_l Z top.height lo row rx pres full lim move ph qq
  have answer := result.height_l ot'.transitive tv
  haveₛ⟨_,crit,_⟩ := act.critical
  have low : M.MemberSubset τ Y := fun _ u => ((hy _).mp (tv _ u)).1
  refine ⟨p,ζ,p',ζ',full,answer,lim,lim',pp,move,q',key,range,?_,?_⟩
  · exact fun _ rl _ yy => act.local_term_l Z top layer.theory keep up.image hx gen rl qq yy
  intro r W u lr rd hp strong tag
  exact answer.no_generator_l Z hw ob ly hy uq.target wy lev (g := .step β n E τ)
    low dst h'y key range.1 crit.ordinal range.2.1 lr rd hp strong tag

end YesMetaZFC.SetTheory.LargeCardinal
