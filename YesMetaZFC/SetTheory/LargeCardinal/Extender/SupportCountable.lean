import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLevels
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportWellFounded

/-! # 外部可数条件与支撑商良基性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω A₀ X e R S j d f g P i x a r A V n H F q m E B : M.Domain}
variable {L Q T G U : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (dc : Dc_d I ω) (wl : M.MemberSubset ω L)
    (base : Ew_source_d k ω d L X F)
include Z hw dc wl base

/-- 只检验单射列的逐段纤维，就能同时实现任意可数多个大条件。
先枚举全部坐标，再把一条共同分支延拓为 L 上的赋值。 -/
theoremₛ Ew_source_d.realize_l
    (cc : ∀ H f, Ef_levels_d ω d H → Es_fiber_d I ω L F H f →
      M.IsSetInjectionFromTo I f ω L → ∃ g, Ef_fiber_d ω d H g)
    (Q : M.Domain) (big : ∀ i, M.mem i ω → Ew_big_d ω d L F (fun e => Rd_entry_d i e Q)) :
    ∃ e, Fn0_d L d e ∧ ∀ i, M.mem i ω → Rd_entry_d i e Q := by
  haveₛ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw L
  haveₛ⟨A,B,fa,fb,test⟩ := base.tests_l Z hw dc seq big
  have large i a E V (ia : Rd_entry_d i a A) (ie : Rd_entry_d i E B) (av : Rd_entry_d a V F) :
      M.mem E V := by
    haveₛ⟨_,_,_,au,eu,_⟩ := test i a E ia ie
    exact base.measures.function _ _ _ au av ▸ eu
  haveₛ⟨T,size,coords⟩ := ec_coordinates_l Z hw seq fa
  have sub : M.MemberSubset T L := by
    intro x xt
    haveₛ⟨i,a,j,ia,jx⟩ := (coords x).mp xt
    haveₛ⟨_,_,ha⟩ := (seq a).mp (fa.bound_l ia).2
    exact ha.output_mem_of_pairMember jx
  haveₛ⟨f,inj,cover⟩ := ec_cover_l Z hw wl sub size
  have reach i a j x (ia : Rd_entry_d i a A) (jx : Rd_entry_d j x a) :=
    cover x ((coords x).mpr ⟨i,a,j,ia,jx⟩)
  haveₛ⟨H,levels,hit,read⟩ := base.levels_l Z hw seq fa fb large dc inj
  haveₛ⟨g,branch⟩ := cc H f levels hit inj
  haveₛ⟨e,fe,eg⟩ := ew_extend_l Z base.nonempty ((co_inj0_iff_l k).mpr inj) branch.1
  refine ⟨e,fe,fun i iw => ?_⟩
  haveₛ⟨a,_,ia⟩ := fa.2.1 _ iw
  haveₛ⟨P,_,ip⟩ := fb.2.1 _ iw
  haveₛ⟨n,_,an,_,_,force⟩ := test i a P ia ip
  haveₛ⟨r,rp,m,q,mq,qa,qr⟩ := ec_levels_realize_l Z hw seq fa inj reach branch read i a P ia ip
  obtain rfl := qa.1.domain_eq_l Z.1 an
  exact force e fe r (Cp0_d.assoc_l (fn0_of_function_l k inj.1) mq qa fe eg qr) rp

/-- 原始商不良基时，坏测试可以取在互异的可数坐标上。 -/
theoremₛ Ew_raw_d.bad_tests_l (raw : Ew_raw_d ω d L A₀ U F G R) (ill : ¬ Wf_rel_d G R) :
    ∃ H f, Ef_levels_d ω d H ∧ Es_fiber_d I ω L F H f ∧
      M.IsSetInjectionFromTo I f ω L ∧ ¬ ∃ g, Ef_fiber_d ω d H g := by
  apply Classical.byContradiction
  intro no
  apply ill
  apply raw.wf_of_joint_l Z hw dc
  exact base.realize_l Z hw dc wl fun H f levels hit inj =>
    Classical.byContradiction fun miss => no ⟨H,f,levels,hit,inj,miss⟩

end YesMetaZFC.SetTheory.LargeCardinal
