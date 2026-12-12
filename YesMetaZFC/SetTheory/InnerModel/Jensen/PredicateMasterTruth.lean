import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNativeSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 主码的层内统一真值式

把主码行上的配对、有限赋值、程序编号及语法根全部读成有界证书。
真值部分复用原生 Σ₁ 求值，因而整张主码由同一个层内 Σ₁ 式定义。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_mt_row_d / ra_mt_row_m (q ρ x t j s a i m v:19) in M using k,k.1 :=
  ⟪x ∈ ρ ∧ kpair0_sat_l(q,x,t) ∧ kpair0_sat_l(t,j,s) ∧ KP.n0_sat_l(m) ∧ Fn0_d(m,ρ,s) ∧
    Ra_ix_d(v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9],a,v[10],v[11],v[12],v[13],v[14],v[15],i,j) ∧
    Formula.satisfies_isTransitive_iff(v[16]) ∧ v[11] ∈ v[16] ∧
    Ss1_roots0_d(v[16],v[11],v[10],v[17],v[18]) ∧ v[12] ∈ v[18]⟫

private theorem ra_mt_row_delta_l {d} (q ρ x t j s a i m : Term d) (v : Fin 19 → Term d) :
    (ra_mt_row_m q ρ x t j s a i m v).IsDelta0 :=
  .conj (.mem ..) <| .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (KP.n0_delta_l _) <| .conj (fn0_delta_l ..) <| .conj (ra_ix_delta_l ..) <|
    .conj (Formula.isTransitive_delta0 _) <| .conj (.mem ..) (.conj (ss1_roots0_delta_l ..) (.mem ..))

/-- 投影界本身可作参数时，一条统一的 Σ₁ 式恰好读出整张主码。 -/
theorem Ra_mc_d.definable_l (Z : M.Models ZF) {ω A α e Y R ρ u Q : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R) (ρY : M.mem ρ Y) (uY : M.mem u Y)
    (code : Ra_mc_d (ZF.modelsKP Z) ω e Y ρ u Q) :
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ q : {z // M.mem z Y}, Formula.satisfies
        (⟨fun j => [q,⟨ρ,ρY⟩,⟨u,uY⟩].get j,fun _ => ⟨u,uY⟩⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 3) φ ↔ M.mem q.val Q := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hY
  let cl := (ja_value_closed_l K oa hY).1
  let N := smdl_structure_l I (R := R) hs.1.2.1
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l K
  have nn x : KP.N0_d x ↔ M.mem x ω := (nat x).symm.trans (hw'.eq_l Z.1 hw ▸ Iff.rfl)
  have nt x (h : M.mem x ω) := ja_natural_mem_l Z hY uY ((nn x).mpr h)
  -- 外层的七个坐标描述被查询行，内层的十九个坐标核验原生编号和语法。
  let slots (j : Fin 19) : Term 29 := .bound ⟨j.val,by omega⟩
  let D := ra_mt_row_m (.bound 26) (.bound 27) (.bound 19) (.bound 20) (.bound 21) (.bound 22)
    (.bound 23) (.bound 24) (.bound 25) slots
  let arg : Fin 5 → Term 29 := fun j => .bound (([19,28,23,24,22] : List (Fin 29)).get j)
  have dD : D.IsDelta0 := ra_mt_row_delta_l ..
  have cD : D.FreeClosed := by balance [ra_mt_row_m_freeClosed, Eq.refl]
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dD) (pr_base_closed_l D cD) (pr_swt_sigma1_l.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) pr_swt_m).mpr pr_swt_closed_l)
  refine ⟨rt_exists_m 7 (rt_exists_m 19 ψ),(hψ.rt_exists_l (n := 19)).rt_exists_l (n := 7),
    (rt_exists_closed_l _).mpr ((rt_exists_closed_l _).mpr cψ),fun q => ?_⟩
  let η : Env N 3 := ⟨fun j => [q,⟨ρ,ρY⟩,⟨u,uY⟩].get j,fun _ => ⟨u,uY⟩⟩
  let σ (a : Fin 7 → N.Domain) (v : Fin 19 → N.Domain) := rt_push_d (rt_push_d η 7 a) 19 v
  let ξ (a : Fin 7 → N.Domain) : Env N 5 := ⟨fun j => [a 0,⟨u,uY⟩,a 4,a 5,a 3].get j,fun _ => ⟨u,uY⟩⟩
  have row (a : Fin 7 → N.Domain) (v : Fin 19 → N.Domain) :
      Formula.satisfies (σ a v) ψ ↔
        Ra_mt_row_d k q.val ρ (a 0).val (a 1).val (a 2).val (a 3).val (a 4).val (a 5).val (a 6).val
          (fun j => (v j).val) ∧ Formula.satisfies (ξ a) pr_swt_m := by
    refine (read (σ a v)).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k hs tr _ _ dD]
      dsimp only [D]
      rw [ra_mt_row_sat_l k]
      have eq j : (slots j).eval (σ a v) = v j := rt_push_new_l (rt_push_d η 7 a) v j
      simp only [pr_eval_l,eq]
      rfl
    · refine (Formula.satisfies_bind_closed_l ⟨pr_swt_m,pr_swt_closed_l⟩ _ (.bound 28) arg).trans ?_
      apply Formula.closed_env_l _ pr_swt_closed_l
      funext j
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) j
  change Formula.satisfies η (rt_exists_m 7 (rt_exists_m 19 ψ)) ↔ _
  simp only [rt_exists_sat_l]
  constructor
  · rintro ⟨a,v,h⟩
    obtain ⟨⟨xρ,kq,kt,nw,fn,ix,tr',fW,roots,rr⟩,sat⟩ := (row a v).mp h
    obtain_dep ⟨f,num,iw,idx⟩ := ix.read_l Z hw
    have hf : Ss1_formula_d I ω (a 4).val (v 10).val (v 11).val (v 12).val :=
      ⟨f, (v 17).val, (v 18).val, (ss1_roots0_read_l tr' fW).mp roots,rr⟩
    have yes := (pr_swt_read_l Z hw oa hY hs (fun _ _ => Iff.rfl) (ξ a) hf iw).mp sat
    exact (code q.val).mpr ⟨_,_,_,_,kq,kt,xρ,⟨_,(nn _).mp nw,fn0_function_l k fn⟩,_,_,_,_,_,_,iw,idx,num,hf,yes⟩
  · intro h
    obtain_dep ⟨x,t,j,s,kq,kt,xρ,⟨m,mw,fs⟩,z,i,a,n,F,r,iw,idx,num,ha,yes⟩ := (code q.val).mp h
    obtain ⟨xY,tY⟩ := kq.mem_l M tr q.property
    obtain ⟨jY,sY⟩ := kt.mem_l M tr tY
    have aY := rd_sformula_mem_l Z hw cl nt ha.1
    have fY := (ha.1.1.mem_l M tr aY).1
    obtain_dep ⟨W,wY,tw,fW⟩ := ja_transitive_enclosure_l Z hY fY
    obtain_dep ⟨U,b,X,θ,P,d,V,θ',P',H,G,c,z',j',u'Y,bY,x'Y,θY,pY,dY,vY,θ'Y,p'Y,hY',gY,cY,zY,_,ix⟩ :=
      ja_ix_exists_l Z hw oa hY nt iw ha.1
    obtain_dep ⟨_,num',_,idx'⟩ := ix.read_l Z hw
    have jj := oc_pair_unique_l I Z (sc_num_unique_l I Z num' num ▸ idx') idx
    subst j'
    obtain_dep ⟨hf,T,E,roots,re⟩ := ha
    let ow := hw.isOrdinal k
    have finite {B} (sub : M.MemberSubset B n) : M.mem B Y :=
      rd_finite_mem_l Z hw cl uY (ZF.finite_subset_l I Z
        ⟨n,hf.2.1.1,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ sub)
        (fun x hx => nt x (ow.transitive n hf.2.1.1 x (sub x hx)))
    let v : Fin 19 → N.Domain := fun j =>
      [⟨U,u'Y⟩,⟨b,bY⟩,⟨X,x'Y⟩,⟨θ,θY⟩,⟨P,pY⟩,⟨d,dY⟩,⟨V,vY⟩,⟨θ',θ'Y⟩,⟨P',p'Y⟩,⟨H,hY'⟩,⟨n,nt n hf.2.1.1⟩,
        ⟨F,fY⟩,⟨r,nt r (ow.transitive n hf.2.1.1 r hf.2.2)⟩,⟨G,gY⟩,⟨c,cY⟩,⟨z',zY⟩,⟨W,wY⟩,⟨T,finite roots.1.1⟩,⟨E,finite roots.2.1⟩].get j
    let d₀ : Fin 7 → N.Domain := fun k => [⟨x,xY⟩,⟨t,tY⟩,⟨j,jY⟩,⟨s,sY⟩,⟨a,aY⟩,⟨i,nt i iw⟩,⟨m,nt m mw⟩].get k
    have form : Ss1_formula_d I ω a n F r := ⟨hf,T,E,roots,re⟩
    exact ⟨d₀,v,(row d₀ v).mpr ⟨⟨xρ,kq,kt,(nn m).mpr mw,fn0_of_function_l k fs,ix,tw,fW,
      (ss1_roots0_read_l tw fW).mpr roots,re⟩,(pr_swt_read_l Z hw oa hY hs (fun _ _ => Iff.rfl) (ξ d₀) form iw).mpr yes⟩⟩

end YesMetaZFC.SetTheory.InnerModel
