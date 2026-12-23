import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedDescent
import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 含有扩张子图的源上下降列强制层号可数共尾
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d f g P P' i a b r A V n h H D F q : M.Domain}
variable {p v α E E' B J L T U W Y' K K' O C K₁ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

set_predicate Eb_stage_d / eb_stage_m (A X q g i b) in M using (Extensional M) :=
  ⟪∃ E U, rd_entry0_sat_l(i,E,g) ∧ InnerModel.ja_value_sat_l(A,b,U) ∧
    ∃ a, ∃ f ∈ U, ∃ D ∈ U, Fn0_d(D,X,f) ∧ Ep_repr_d(q,a,f,E)⟫

include Z in
/-- 把下降列每项的代表与定义域第一次同时出现的层号组成函数。
若这些层号有共同上界，就能在同一个有界代表关系中读出整条下降列。 -/
theoremₛ It_local_d.descent_height_l (source : Ep_source_d I ω d K' X R)
    (owner : Ep_source_d I ω d K₁ Y S) (dc : Dc_d I ω)
    (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (other : Sc_branch_d ω Y) (fx : M.mem F X)
    (agree : Ea_agree_d ω d Y X) (loc : It_local_d I ω Y S d L F)
    (sys : Ep_system_d I ω d L X R F J O H D p T V) (built : Di_limit_d D p T V q C W)
    (fg : Fn0_d ω C g) (desc : Wf_desc_d W g) :
    M.IsCofinality I ω α ∧ ∃ h, Fn0_d ω α h ∧
      (∀ i b, Rd_entry_d i b h → Eb_stage_d A X q g i b ∧ ∀ r, M.mem r b → ¬ Eb_stage_d A X q g i r) ∧
      ∀ r, M.mem r α → ∃ i b, Rd_entry_d i b h ∧ M.mem r b := by
  have hw := source.omega
  have family := (loc.measures_l Z hw (owner.read_source_l Z) owner.code owner.theory).transfer_l agree
  obtainₛ h,fh,read := ⟪i ∈ ω ↦ b ∈ α | b ∈ α ∧ Eb_stage_d(A,X,q,g,i,b) ∧
      ∀ r ∈ b, ¬ Eb_stage_d(A,X,q,g,i,r)⟫ using I
  case total =>
    intro i iw
    haveₛ⟨E,ec,ie⟩ := fg.2.1 _ iw
    haveₛ⟨n,a,U,f,nw,_,_,sp,ff,fn,rep⟩ := ep_repr_surjective_l Z family sys built ec
    have ux := source.space_mem_l Z nw sp
    haveₛ⟨B,bx,pair⟩ := (ja_value_closed_l K lim.1 lx).1.exists_l k .pair ff ux ff
    haveₛ⟨b,ba,Y',ly,by'⟩ := (ja_limit_l K lim lx B).mp bx
    have sub := ja_value_trans_l K ly _ by'
    obtainₛ P,cut := ⟪b ∈ α | Eb_stage_d(A,X,q,g,i,b)⟫
    have bp := (cut _).mpr ⟨ba,E,Y',ie,ly,a,f,sub _ ((pair f).mpr (.inl rfl)),
      U,sub _ ((pair U).mpr (.inr rfl)),fn,rep⟩
    haveₛ⟨v,vp,min⟩ := KP.mem_minimal_exists_d k ⟨b,bp⟩
    obtain ⟨va,at'⟩ := (cut _).mp vp
    exact ⟨v,va,at',fun r rv early => min _ ((cut _).mpr ⟨lim.1.transitive _ va _ rv,early⟩) rv⟩
  case unique =>
    rintro i _ b c ⟨ba,hb,min⟩ ⟨ca,hc,first⟩
    rcases lim.1.compare_eq_l Z.1 ba ca with eq | bc | cb
    · exact eq
    · exact (first _ bc hb).elim
    exact (min _ cb hc).elim
  have unbounded r (ra : M.mem r α) : ∃ i b, Rd_entry_d i b h ∧ M.mem r b := by
    apply Classical.byContradiction
    intro no
    haveₛ⟨B,lb⟩ := ja_value_exists_l K A r
    have bx := ja_value_mem_l K ra lb lx
    obtainₛ P,ran := ⟪ranₛ(g)⟫ via (fn0_function_l k fg)
    have wf : Wf_rel_d P W := by
      apply loc.bounded_wf_l Z source owner dc (source.level_branch_l Z lim lx) other fx
        agree sys built bx (ja_value_trans_l K lb)
      intro E ep
      haveₛ⟨i,ie⟩ := (ran E).mp ep
      haveₛ⟨b,ba,ib⟩ := fh.2.2 _ (fg.bound_l ie).1
      have sub : M.MemberSubset b r := by
        rcases lim.1.compare_eq_l Z.1 ba ra with eq | br | rb
        · exact eq ▸ fun _ h => h
        · exact (lim.1.mem ra).transitive _ br
        exact (no ⟨i,b,ib,rb⟩).elim
      haveₛ⟨_,_,⟨E',U,ie',lu,a,f,fu,P',pu,fn,rep⟩,_⟩ := (read _ _).mp ib
      obtain rfl := (fn0_function_l k fg).1.2 _ _ _ ie' ie
      have up := ja_value_mono_l K sub lu lb
      exact ⟨a,f,P',up _ fu,up _ pu,fn,rep⟩
    exact wf_no_desc_l Z hw wf (fg.retarget_l (fun i E ie => (ran _).mpr ⟨i,ie⟩)) desc
  refine ⟨?_,h,fn0_of_function_l k fh,fun i b ib => ((read _ _).mp ib).2.2,unbounded⟩
  obtainₛ P,ran := ⟪ranₛ(h)⟫ via fh
  have sub : M.MemberSubset P α := fun b bp => ((ran _).mp bp).elim fun _ ib => fh.output_mem_of_pairMember ib
  have size : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  refine (ZF.cf_omega_countable_l I Z hw).mpr ⟨P,⟨lim,sub,fun r =>
    ⟨fun ra => ?_,fun ⟨b,bp,rb⟩ => lim.1.transitive _ (sub _ bp) _ rb⟩⟩,
    (fillₛ ZF.range_size_l via [hw.isOrdinal k])⟩
  haveₛ⟨i,b,ib,rb⟩ := unbounded _ ra
  exact ⟨b,(ran b).mpr ⟨i,ib⟩,rb⟩

end YesMetaZFC.SetTheory.LargeCardinal
