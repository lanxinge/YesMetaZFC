import YesMetaZFC.SetTheory.LargeCardinal.Extender.CoherentRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Restriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.OwnerFiber
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Intersection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Principal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Atoms
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedNormal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Pullback
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection

/-! # 从可读记录构造供体认可的短扩张子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d γ f g P i a b r A V n h H D F : M.Domain}
variable {q p α β μ m B B' L s T U W N θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (row : Eg_record_d k ω P L d F X)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d P γ N)
    (acc : Ra_acceptable_d k P γ) (inside : M.mem L N)
include Z hw row og ln acc inside

/-- 供体只要不能把行号压到临界点，就能用自身的全部测试和函数
逐项验证这条扩张子。被动记录提供整张图，低层限制提供其测度。 -/
theoremₛ Eg_record_d.axioms_l (large : ¬ Ra_number_d d N L) :
    M.mem F N ∧ Ex_owner_d I ω d L F N := by
  haveₛ⟨lg,xn,wd,card,θ,V,W,j,S,lt,lv,agree,edge,seq,fam,_⟩ := row.restrict_l Z hw og ln acc inside large
  haveₛ⟨e,crit,sub⟩ := edge.critical
  have tr := ja_value_trans_l K ln
  have cn := (ja_value_closed_l K og ln).1
  have cv := (ja_value_closed_l K lt.1 lv).1
  have map := edge.map
  have ol := edge.length
  have powers := agree.powers_l Z hw lt.1 lv cn
  have localAcc : Ra_acceptable_d k P L := fun i h => acc i (og.transitive _ lg _ h)
  have fn := row.internal_l Z hw localAcc og ln inside
  have ultra := (fam.measures_l Z map hw edge.src crit.image seq sub).transfer_l powers
  have coh := (fam.compatible_l Z hw lt.1 lv map crit.image sub).transfer_l Z powers
  have normal := fam.normal_l Z hw lt.1 lv agree cn map crit.image seq sub
    (fun _ h _ _ ha => ol.transitive _ h _ ha)
  refine ⟨fn,hw,crit.ordinal,?_,wd,ol,edge.above,fam.1,ultra,?_,?_,?_,normal,?_,
    (fun _ _ _ _ => fam.nonprincipal_l Z hw edge.src map crit seq),?_⟩
  · intro i id' f fx bij
    haveₛ⟨g,gx,inv,_⟩ := ja_inverse_bij_l Z og ln (tr _ card.1 _ id') card.1 fx bij
    exact card.2.2 i id' ⟨g,gx,(co_inj0_iff_l k).mpr inv.1⟩
  · intro m n q a b U R A mw nw an fq fa ab ar bu test
    haveₛ⟨B,pull,eq⟩ := coh m n q a b U R A mw nw an fq fa ab ar bu test
    haveₛ⟨B',bn,pull'⟩ := eo_pull_l Z hw og ln card.1 mw nw fq an
    obtain rfl := Z.1.eq_of_same_members B B' fun s => (pull s).trans (pull' s).symm
    exact ⟨B,bn,pull,eq⟩
  · intro n a U D nw fa au sp μ md f fx ff
    exact fam.short_meet_l Z hw lt.1 lv og ln agree map crit sub nw fa au sp
      (rd_entry_transitive_l tr fn au).2 md fx ff
  · intro p n a U i r α β nw fa au ia ra
    haveₛ⟨T,tv,sat,hit⟩ := fam.comparison_l Z hw lt.1 lv map crit sub p nw fa au ia ra
    exact ⟨T,agree.sub _ tv,sat,hit⟩
  · intro n a U nw fa au A an
    haveₛ⟨D,dv,sp⟩ := edge.src.space n nw
    have fa' := fa.mono_target_l (ol.transitive _ edge.above)
    have hit := fam.filter_l Z sp fa' au
    have read (ad : M.MemberSubset A D) :=
      fam.principal_l Z hw edge.src map crit ol edge.above nw fa au (agree.subset_l k cv cn dv an ad)
    exact ⟨fun h => (read ((hit A).mp h).1).mp h,
      fun h => (read (fun s sa => (sp s).mpr (h.1 s sa))).mpr h⟩
  intro H f hn _ levels lift
  haveₛ⟨g,gx,sol⟩ := row.owner_fiber_l Z hw og ln acc inside large hn levels lift
  exact ⟨g,tr _ xn _ gx,sol⟩

/-- 对记录所给出的行，供体内部的短扩张子公式恰好等价于
供体中不存在把行号单射到临界点的函数。 -/
theoremₛ Eg_record_d.local_iff_l (code : ∃ c, Smem_d I c N R) :
    It_local_d I ω N R d L F ↔ ¬ Ra_number_d d N L := by
  constructor
  · intro loc
    haveₛ⟨c,mn⟩ := code
    exact (row.level_l Z).2.2.2.large_l Z hw og ln mn loc
  intro large
  haveₛ⟨fn,axioms⟩ := row.axioms_l Z hw og ln acc inside large
  have cl := (ja_value_closed_l K og ln).1
  exact axioms.local_l Z (ja_value_trans_l K ln)
    (fun _ _ ax bx => cl.exists_l k .pair ax bx ax)
    (fun _ _ ax bx => cl.exists_l k .diff ax bx ax) inside fn code

end YesMetaZFC.SetTheory.LargeCardinal
