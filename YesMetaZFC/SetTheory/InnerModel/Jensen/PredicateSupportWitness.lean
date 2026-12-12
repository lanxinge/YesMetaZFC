import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportPullback
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 从较小归约编译原层见证

用较小归约里的有限枚举和上界编译取值程序。嵌入搬运枚举、末坐标和
名字证书，原层因而使用这份在源头编译的名字来选出见证。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_pn_d / ra_pn_m (U n l P b s F) in M using k,k.1 :=
  ⟪Fn0_d(n,P,s) ∧ (∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,s)) ∧ P ⊆ b ∧
    Fn0_d(l,U,F) ∧ Ra_fs_append_d(n,s,F,b)⟫

private theorem ra_pn_delta_l {d} (U n l P b s F : Term d) : (ra_pn_m U n l P b s F).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <|
    .conj (.atom ..) (.conj (fn0_delta_l ..) (ra_fs_append_delta_l ..))

/-- 先在源归约编译查询，再搬运有限赋值。程序的查询行可对任意返回值作检验。 -/
theorem Ra_r1_d.pullback_program_l (Z : M.Models ZF)
    {ω A α c C R ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j P P' : M.Domain}
    (hw : M.IsOmega ω) (hC : Ja_value_d A α C) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) (pc : M.mem p C)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀) (low₀ : M.MemberSubset ρ₀ B₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (pp : Rd_entry_d P P' j) (pf : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (pr : M.MemberSubset P ρ₀)
    {φ : Formula 1 3} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed) :
    let I := kp_pair_l (ZF.modelsKP Z)
    let η (x : {y // M.mem y C}) : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
      ⟨fun u => [x,⟨P',h.initial P' (f.inject.1.output_mem_of_pairMember pp)⟩,⟨p,pc⟩].get u,fun _ => ⟨p,pc⟩⟩
    ∃ a u D r i l F F', Ss1_formula_d I ω a u D r ∧ M.mem i ω ∧ M.mem l ω ∧
      M.IsSetFunctionFromTo I F l ρ₀ ∧ M.IsSetFunctionFromTo I F' l ρ ∧
      Rd_entry_d F F' j ∧ Rd_entry_d a a j ∧ Rd_entry_d i i j ∧
      ∀ x, Ssk_wit_d I ω c C p a i F' x.val ↔ Formula.satisfies (η x) φ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr₀ := ja_value_trans_l K h₀
  let tr := ja_value_trans_l K h.level
  let trC := ja_value_trans_l K hC
  let cl₀ := (ja_value_closed_l K ob₀ h₀).1
  have ωρ₀ := ra_limit_omega_l Z hw lim₀
  have nat₀ x (hx : M.mem x ω) := low₀ x (ωρ₀ x hx)
  have pB := f.inject.1.input_mem_of_pairMember pp
  have p'C := h.initial P' (f.inject.1.output_mem_of_pairMember pp)
  obtain_dep ⟨m,mw,le⟩ := pf
  obtain_dep ⟨n,s,nw,_,se⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  have un : M.IsUnionOf ρ₀ ρ₀ := fun x => ⟨lim₀.2.2 x,fun ⟨b,br,xb⟩ => lim₀.1.transitive b br x xb⟩
  obtain_dep ⟨b,br,cap⟩ := ZF.finite_union_bound_l I Z hw lim₀.1 un lim₀.2.1 ⟨m,mw,le⟩ pr
  obtain_dep ⟨a,u,D,r,i,l,ha,iw,lw,nl,read⟩ := pr_s1_finite_value_l I Z hw nw hφ cφ
  have fn := se.1.1
  obtain_dep ⟨F,fF,app⟩ := Combinatorics.tr_append_l I k ((hw.isOrdinal k).mem nw) nl (fn.mono_target_l I pr) br
  have fB := rd_finite_seq_mem_l Z hw cl₀ pB lw (fF.mono_target_l I low₀)
  have sB := rd_finite_seq_mem_l Z hw cl₀ pB nw (fn.mono_target_l I (tr₀ P pB))
  obtain_dep ⟨U,uB,tu,fU⟩ := ja_transitive_enclosure_l Z h₀ fB
  have src : Ra_pn_d U n l P b s F :=
    ⟨fn0_of_function_l k fn,se.2,cap,(fn0_of_function_l k fF).retarget_l (fun _ _ h => (rd_entry_transitive_l tu fU h).2),
      ra_fs_append_of_l k fn.1.1 fF.1.1 app⟩
  obtain_dep ⟨U',_,uu⟩ := f.inject.1.2.2 U uB
  obtain_dep ⟨b',_,bb⟩ := f.inject.1.2.2 b (low₀ b br)
  obtain_dep ⟨s',_,ss⟩ := f.inject.1.2.2 s sB
  obtain_dep ⟨F',_,ff⟩ := f.inject.1.2.2 F fB
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have fixed := f.hf_fixed_l Z hw rank s₀ h.model tr₀ tr cl₀ nat₀
  have hf x (hx : M.mem x ω) := ZF.v_ordinal_mem_l I Z rank hx
  have nn := fixed n (hf n nw)
  have ll := fixed l (hf l lw)
  let Θ (U P b s F : M.Domain) : Env M 7 := ⟨fun q => [U,n,l,P,b,s,F].get q,fun _ => U⟩
  let ψ := ra_pn_m (.bound 0 : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have sat U P b s F : Formula.satisfies (Θ U P b s F) ψ ↔ Ra_pn_d U n l P b s F := ra_pn_sat_l k ..
  have cp : ψ.FreeClosed := by balance [ra_pn_m_freeClosed, Eq.refl]
  have image : ∀ q, Rd_entry_d ((Θ U P b s F).bound q) ((Θ U' P' b' s' F').bound q) j :=
    Fin.cases uu (Fin.cases nn (Fin.cases ll (Fin.cases pp (Fin.cases bb (Fin.cases ss (Fin.cases ff (fun q => q.elim0)))))))
  have dst := (sat ..).mp ((f.base_l I k s₀ h.model tr₀ tr (ra_pn_delta_l ..) cp _ _ image).mp ((sat ..).mpr src))
  obtain_dep ⟨sf,onto,cap',fF',app'⟩ := dst
  have p'r := (f.low_image_l Z hw s₀ h.model tr₀ tr cl₀ nat₀ lim₀.1 h.height pp ⟨m,mw,le⟩ pr).2
  have b'r := (h.height b').mpr ⟨f.inject.1.output_mem_of_pairMember bb,
    (f.ordinal_l k s₀ h.model tr₀ tr bb).mp (lim₀.1.mem br)⟩
  have fr := fn0_function_l k (fF'.retarget_l (C := ρ) (fun y z yz =>
    ((app'.entry_l Z.1).mp yz).elim (fun h => p'r z (sf.bound_l h).2) (fun h => h.2.symm ▸ b'r)))
  have aV := rd_sformula_mem_l Z hw (rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank) hf ha.1
  have aa := fixed a aV
  have ii := fixed i (hf i iw)
  exact ⟨a,u,D,r,i,l,F,F',ha,iw,lw,fF,fr,ff,aa,ii,fun x =>
    read (fn0_function_l k sf) onto cap' (fr.mono_target_l I (fun y hy => h.initial y ((h.height y).mp hy).1))
      (fun _ _ => app'.entry_l Z.1) hs trC pc p'C x⟩

/-- 只要目标原层存在见证，较小归约即可用自己的有限序数支持命名该规范见证。 -/
theorem Ra_r1_d.pullback_witness_l (Z : M.Models ZF)
    {ω A α c C R L γ ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j P P' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) (pc : M.mem p C)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (pp : Rd_entry_d P P' j) (pf : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (pr : M.MemberSubset P ρ₀)
    {φ : Formula 1 3} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed) :
    let I := kp_pair_l (ZF.modelsKP Z)
    let η (x : {y // M.mem y C}) : Env (smdl_structure_l I (R := R) hs.1.2.1) 3 :=
      ⟨fun u => [x,⟨P',h.initial P' (f.inject.1.output_mem_of_pairMember pp)⟩,⟨p,pc⟩].get u,fun _ => ⟨p,pc⟩⟩
    (∃ x, Formula.satisfies (η x) φ) →
      ∃ (T T' : M.Domain) (x : {y // M.mem y C}), Finite_d I ω T ∧ M.MemberSubset T ρ₀ ∧ Rd_entry_d T T' j ∧
        Ra_nv_val_d (ZF.modelsKP Z) A C L p T' x.val ∧ Formula.satisfies (η x) φ := by
  dsimp only
  intro ex
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let tr₀ := ja_value_trans_l (ZF.models_kpi_l Z) h₀
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) h.level
  have ωρ₀ := ra_limit_omega_l Z hw lim₀
  have low₀ x (hx : M.mem x ρ₀) := ((ht₀ x).mp hx).1
  obtain_dep ⟨a,u,D,r,i,l,F,F',ha,iw,lw,fF,_,ff,aa,ii,test⟩ :=
    h.pullback_program_l Z hw hC hs pc ob₀ h₀ lim₀ low₀ s₀ f pp pf pr hφ cφ
  have f'B := f.inject.1.output_mem_of_pairMember ff
  have aC := h.initial a (f.inject.1.output_mem_of_pairMember aa)
  have iC := h.initial i (f.inject.1.output_mem_of_pairMember ii)
  let ξ : Env (smdl_structure_l I (R := R) hs.1.2.1) 4 :=
    ⟨fun q => [⟨p,pc⟩,⟨a,aC⟩,⟨i,iC⟩,⟨F',h.initial F' f'B⟩].get q,fun _ => ⟨p,pc⟩⟩
  have sk := ja_skw_l Z hw oa hC hs (fun _ _ => Iff.rfl) ξ ha iw
  obtain_dep ⟨x,satx,_⟩ := sk.2 (ex.imp fun x hx => (test x).mpr hx)
  have val := (pr_skw_read_l Z oa hC og hL hs (fun _ _ => Iff.rfl) (ξ.push x)).mp satx
  obtain_dep ⟨W,T,wB,tB,fin,small,name⟩ := ja_ns_exists_l Z hw ob₀ h₀ lim₀ ωρ₀ low₀ iw lw ha fF
  obtain_dep ⟨W',w'B,ww⟩ := f.inject.1.2.2 W wB
  obtain_dep ⟨T',_,tt⟩ := f.inject.1.2.2 T tB
  have name' := (Ra_ns_d.image_l k s₀ h.model f tr₀ tr ww tt aa ii ff).mp name
  exact ⟨T,T',x,fin,small,tt,⟨W',h.initial W' w'B,a,i,F',name',val⟩,(test x).mp (sk.1 x satx)⟩

end YesMetaZFC.SetTheory.InnerModel
