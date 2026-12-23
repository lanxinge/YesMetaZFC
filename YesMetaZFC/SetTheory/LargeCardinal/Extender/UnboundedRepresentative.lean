import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedDescent
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSourcePower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedSource

/-! # 最大基数上的无界代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f g P i y a b r A V n z t h H : M.Domain}
variable {D F q p u α μ m E E' B J L Q s T c' U W N Q' H' K : M.Domain}
variable {K' O C K₁ Z₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

/-- 函数在测度意义下无界。任何正集上的值都不能落在 μ 的一个真初段内。 -/
set_predicate Eb_unbounded_d / eb_unbounded_m (D μ U g) in M :=
  ⟪Fn0_d(D,μ,g) ∧ ∀ r ∈ μ, ∀ P ∈ U,
    ¬ ∀ i ∈ P, ∃ z ∈ r, rd_entry0_sat_l(i,z,g)⟫

include Z in
/-- 用最大基数 μ 给一次下降所需的公共值域编号。若每项均可在某个正集上
把编号限制到 μ 以下，就能在同一早层内重取所有代表，违反有界良基性。 -/
theoremₛ It_local_d.unbounded_l (source : Ep_source_d I ω d K' X R)
    (owner : Ep_source_d I ω d K₁ Y S) (dc : Dc_d I ω)
    (lim : M.IsLimitOrdinal α) (lx : InnerModel.Ja_value_d A α X) (acc : Ra_acceptable_d k A α)
    (top : Ra_largest_d μ X) (wd : M.mem ω d) (dm : M.mem d μ)
    (other : Sc_branch_d ω Y) (fx : M.mem F X)
    (agree : Ea_agree_d ω d Y X) (loc : It_local_d I ω Y S d L F)
    (sys : Ep_system_d I ω d L X R F J O H D p T V) (built : Di_limit_d D p T V q C W)
    (model : Smdl_d I c C W) (elem : Di_elementary_d I ω O D p T V)
    (fg : Fn0_d ω C g) (desc : Wf_desc_d W g) :
    ∃ n a Q U h, M.mem n ω ∧ Co_inj0_d n L a ∧ Rd_entry_d a U F ∧
      Ep_space_d d n Q ∧ M.mem h X ∧ Eb_unbounded_d Q μ U h := by
  have hw := source.omega
  have family := (loc.measures_l Z hw (owner.read_source_l Z) owner.code owner.theory).transfer_l agree
  have tr := source.transitive
  have cover : Sc_cover_d X := by
    intro B bx
    haveₛ⟨P,px,tp,bp⟩ := ja_transitive_enclosure_l Z lx bx
    exact ⟨P,px,tp,tp _ bp⟩
  haveₛ⟨B,bx,_,bound⟩ := ep_desc_bound_l Z source cover family sys built model elem fg desc
  haveₛ⟨j,jx,code⟩ := top.2 _ bx
  have inj := (co_inj0_iff_l k).mp code
  have wm := top.1.2.1.transitive _ dm _ wd
  haveₛ⟨b,H',ba,lb,lh,ht⟩ := top.1.level_l Z hw lim.1 lx wm
  have hx := ja_value_mem_l K ba lh lx
  have cl := (ja_value_closed_l K lim.1 lx).1
  haveₛ⟨M',mx,pair⟩ := cl.exists_l k .pair jx bx jx
  haveₛ⟨N,nx,pair'⟩ := cl.exists_l k .pair mx hx mx
  haveₛ⟨u,ua,Z₀,lu,nz⟩ := (ja_limit_l K lim lx N).mp nx
  have tz := ja_value_trans_l K lu
  have mz := tz _ nz _ ((pair' M').mpr (.inl rfl))
  have sub := tz _ (tz _ nz _ ((pair' H').mpr (.inr rfl)))
  have jz := tz _ mz _ ((pair j).mpr (.inl rfl))
  have bz := tz _ mz _ ((pair B).mpr (.inr rfl))
  have zx := ja_value_mem_l K ua lu lx
  have small := ja_generated_source_l Z hw lb.1 lh ((ht d).mp dm).1
  haveₛ⟨c',src⟩ := source.code
  obtainₛ P,ran := ⟪ranₛ(g)⟫ via (fn0_function_l k fg)
  apply Classical.byContradiction
  intro none
  have wf : Wf_rel_d P W := by
    apply loc.bounded_wf_l Z source owner dc (source.level_branch_l Z lim lx) other fx
      agree sys built zx tz
    intro E ep
    haveₛ⟨i,ie⟩ := (ran _).mp ep
    haveₛ⟨n,a,Q,f,nw,aj,fa,sp,fX,fn,rep⟩ := bound _ _ ie
    haveₛ⟨m,_,fa',one⟩ := (sys.indices a).mp aj
    have eq : m = n := fa'.domain_eq_l Z.1 fa
    subst m
    have key := (co_inj0_iff_l k).mpr ⟨fn0_function_l k fa,one⟩
    haveₛ⟨Q',qh,sp'⟩ := small.space _ nw
    have qh' : M.mem Q H' := Z.1.eq_of_same_members Q' Q (fun s => (sp' s).trans (sp s).symm) ▸ qh
    have qx := tr _ hx _ qh'
    haveₛ⟨U,au⟩ := family.total _ _ nw fa
    haveₛ⟨h,hX,comp⟩ := sc_compose_l Z hw tr src source.theory qx bx fX jx fn
      (code.1.mono_target_l (tr _ top.1.1))
    have out := comp.retarget_l code.1
    have good : ∃ r, M.mem r μ ∧ ∃ T, M.mem T U ∧ ∀ s, M.mem s T → ∃ z, M.mem z r ∧ Rd_entry_d s z h := by
      apply Classical.byContradiction
      intro no
      exact none ⟨n,a,Q,U,h,nw,key,au,sp,hX.1,out.1,fun r rm T tu all => no ⟨r,rm,T,tu,all⟩⟩
    haveₛ⟨r,rm,T,tu,all⟩ := good
    haveₛ⟨t,tz',ft,same⟩ := top.1.recode_l Z hw lim.1 lx acc ba lb lh ht (lim.1.mem ua) lu
      sub bz jz inj qh' fn hX.1 out rm
    have ft' := ft.mono_target_l (tr _ bx)
    haveₛ⟨E',_,rep'⟩ := ep_repr_exists_l Z family sys built aj fa sp (tr _ zx _ tz') ft'
    have eq : E = E' := by
      apply (ep_repr_atoms_l Z family sys built au rep rep').1.mpr
      refine ⟨T,tu,fun s st => ?_⟩
      haveₛ⟨z,zr,sz⟩ := all _ st
      haveₛ⟨y,yb,sy⟩ := fn.2.1 _ (out.1.bound_l sz).1
      exact ⟨y,tr _ bx _ yb,sy,same _ _ sz zr _ sy⟩
    exact ⟨a,t,Q,tz',sub _ qh',ft',eq.symm ▸ rep'⟩
  exact wf_no_desc_l Z hw wf (fg.retarget_l (fun i E ie => (ran _).mpr ⟨i,ie⟩)) desc

end YesMetaZFC.SetTheory.LargeCardinal
