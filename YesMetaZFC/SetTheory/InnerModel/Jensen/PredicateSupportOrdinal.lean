import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections

/-! # 低序数以下的名字取值

对一个名字只编译一次取值测试。所有低于给定序数的返回值共用同一个主码截面，
行对落在源归约中的同一个乘积里，因而可沿有界图反射存在性。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 若来自源头的名字取值落在一个低序数的像以下，该取值已有更小的原序数作原像。 -/
theorem Ra_r1_d.pullback_ordinal_l (Z : M.Models ZF)
    {ω A α c C R ρ p β B Q d S L γ A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j P P' b b' x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) (pc : M.mem p C)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀) (low₀ : M.MemberSubset ρ₀ B₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (pp : Rd_entry_d P P' j) (pf : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (pr : M.MemberSubset P ρ₀)
    (bb : Rd_entry_d b b' j) (br : M.mem b' ρ) (xb : M.mem x b') (val : Ra_nv_val_d (ZF.modelsKP Z) A C L p P' x) :
    ∃ y, M.mem y b ∧ Rd_entry_d y x j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr₀ := ja_value_trans_l K h₀
  let tr := ja_value_trans_l K h.level
  let trC := ja_value_trans_l K hC
  let cl₀ := (ja_value_closed_l K ob₀ h₀).1
  have nat₀ u (uw : M.mem u ω) := low₀ u (ra_limit_omega_l Z hw lim₀ u uw)
  have p'C := h.initial _ (f.inject.1.output_mem_of_pairMember pp)
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η (y : N.Domain) : Env N 3 := ⟨fun u => [y,⟨P',p'C⟩,⟨p,pc⟩].get u,fun _ => ⟨p,pc⟩⟩
  have eval y : Formula.satisfies (η y) pr_nv_point_m ↔ Ra_nv_val_d k A C L p P' y.val :=
    pr_nv_point_read_l Z oa hC og hL hs (η y)
  obtain_dep ⟨a,n,F,r,i,m,s,s',ha,iw,mw,_,fs',ss,_,_,read⟩ :=
    h.pullback_program_l Z hw hC hs pc ob₀ h₀ lim₀ low₀ s₀ f pp pf pr pr_nv_point_sigma1_l pr_nv_point_closed_l
  obtain_dep ⟨z,num⟩ := sc_num_exists_l I Z hw ha.1
  have zw := sc_num_natural_l I Z hw num
  obtain_dep ⟨l,idx⟩ := oc_pair_exists_l I Z ((hw.isOrdinal k).mem zw) ((hw.isOrdinal k).mem iw)
  have lw := oc_pair_natural_l I Z hw zw iw idx
  have ll := f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ l lw
  have sB := f.inject.1.input_mem_of_pairMember ss
  obtain_dep ⟨t,kt⟩ := I.total l s
  have tB := cl₀ .opair l s l (nat₀ l lw) sB (nat₀ l lw) t (rd_opair_value_l Z.1 kt)
  obtain_dep ⟨t',_,tt⟩ := f.inject.1.2.2 t tB
  have kt' := (f.kpair_l k s₀ h.model tr₀ tr ll ss tt).mp kt
  obtain_dep ⟨T,tT,sing⟩ := cl₀.exists_l k .pair tB tB tB
  obtain_dep ⟨U,uB,prod⟩ := cl₀.exists_l k .prod (f.inject.1.input_mem_of_pairMember bb) tT tT
  obtain_dep ⟨U',u'B,uu⟩ := f.inject.1.2.2 U uB
  let σ (b U t : M.Domain) : Env M 3 := ⟨fun i => [b,U,t].get i,fun _ => b⟩
  let cov := Formula.forallMem (.bound 0 : Term 3) (Formula.existsMem (.bound 2) (kpair0_m .newest (.bound 1) (.bound 4)))
  have covRead b U t : Formula.satisfies (σ b U t) cov ↔
      ∀ y, M.mem y b → ∃ q, M.mem q U ∧ KPair_d M q y t := by
    simp only [cov,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  have δ : cov.IsDelta0 := .forallMem _ (.existsMem _ (kpair0_delta_l ..))
  have cl : cov.FreeClosed := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
  have coords : ∀ i, Rd_entry_d ((σ b U t).bound i) ((σ b' U' t').bound i) j := by
    intro a
    exact Fin.cases bb (Fin.cases uu (Fin.cases tt (fun i => i.elim0))) a
  have covers := f.base_l I k s₀ h.model tr₀ tr δ cl (σ b U t) (σ b' U' t') coords
  have source : ∀ y, M.mem y b → ∃ q, M.mem q U ∧ KPair_d M q y t := by
    intro y hy
    obtain_dep ⟨q,pair⟩ := I.total y t
    exact ⟨q,(prod q).mpr ⟨y,t,hy,(sing t).mpr (.inl rfl),pair⟩,pair⟩
  obtain_dep ⟨q',q'U',pair'⟩ := (covRead b' U' t').mp (covers.mp ((covRead b U t).mpr source)) x xb
  have ρo := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) h.index.1 h.index.2.2
  have xr := ρo.transitive b' br x xb
  have hx := (read ⟨x,val.mem_l trC⟩).mpr ((eval _).mpr val)
  have yes := ((spred_read_l I k h.model q' q').1).mp ((h.query_l Z hw xr kt' pair' mw fs' iw idx num ha).2.mpr hx)
  let σ₀ : Env (smdl_structure_l I (R := R₀) s₀.1.2.1) 3 :=
    ⟨fun i => [⟨b,f.inject.1.input_mem_of_pairMember bb⟩,⟨U,uB⟩,⟨t,tB⟩].get i,fun _ => ⟨t,tB⟩⟩
  let σ₁ : Env (smdl_structure_l I (R := S) h.model.1.2.1) 3 :=
    ⟨fun i => [⟨b',f.inject.1.output_mem_of_pairMember bb⟩,⟨U',u'B⟩,⟨t',f.inject.1.output_mem_of_pairMember tt⟩].get i,
      fun _ => ⟨U',u'B⟩⟩
  let ψ : Formula 1 3 := pr_some_m (.bound 0) (pr_some_m (.bound 2)
    (.conj (pr_base_m (kpair0_m .newest (.bound 1) (.bound 4))) (.mem .newest .newest)))
  have ds : Pr_delta_d ψ := .some _ (.some _ (.conj (.pure (kpair0_delta_l ..)) (.predicate _)))
  have cs : ψ.FreeClosed :=
    ⟨pr_mem_closed_l _ _ rfl rfl,pr_mem_closed_l _ _ rfl rfl,
      pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl),rfl,rfl⟩
  have test {c X D R} (s : Spred_d I c X D R) (tr : M.TransitiveSet X)
      (ρ : Env (smdl_structure_l I (R := R) s.1.2.1) 3) : Formula.satisfies ρ ψ ↔
      ∃ y q : {z // M.mem z X}, M.mem y.val (ρ.bound 0).val ∧ M.mem q.val (ρ.bound 1).val ∧
        KPair_d M q.val y.val (ρ.bound 2).val ∧ M.mem q.val D := by
    simp only [ψ,pr_some_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,pr_mem_sat_l I k s,
      pr_base_sat_l I k s tr _ _ (kpair0_delta_l ..),kpair0_sat_l Z.1,pr_eval_l,Formula.satisfies_mem_iff]
    exact ⟨fun ⟨y,hy,q,hq,hp,mark⟩ => ⟨y,q,hy,hq,hp,(spred_read_l I k s q.val q.val).1.mp mark⟩,
      fun ⟨y,q,hy,hq,hp,mark⟩ => ⟨y,hy,q,hq,hp,(spred_read_l I k s q.val q.val).1.mpr mark⟩⟩
  have found := (test h.model tr σ₁).mpr ⟨⟨x,tr b' (f.inject.1.output_mem_of_pairMember bb) x xb⟩,
    ⟨q',tr U' u'B q' q'U'⟩,xb,q'U',pair',yes⟩
  obtain_dep ⟨y,q,hy,_,pair,mark⟩ := (test s₀ tr₀ σ₀).mp
    ((f.source ψ cs ds σ₀ σ₁ (Fin.cases bb (Fin.cases uu (Fin.cases tt (fun i => i.elim0))))).mpr found)
  obtain_dep ⟨y',y'B,yy⟩ := f.inject.1.2.2 y.val y.property
  have yb := (f.mem_l k s₀ h.model yy bb).mp hy
  have yr := ρo.transitive b' br y' yb
  have rel := h.pullback_section_l Z hw ob₀ h₀ lim₀ low₀ s₀ f yy ss yr mw fs' iw idx num ha kt pair
  have vy := (eval ⟨y',h.initial y' y'B⟩).mp ((read _).mp (rel.mp mark))
  have eq := vy.unique_l Z hw (ra_order_coherence_l K og hL).2.1 val
  exact ⟨y.val,hy,eq ▸ yy⟩

end YesMetaZFC.SetTheory.InnerModel
