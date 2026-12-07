import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredMachineLimit
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.TestRun

/-! # 测试壳中高低成对的吸收运行 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

private set_predicate Ab_measured_next_d / ab_measured_next_m (q ω cV V W cU U κ μ j p x) bound in M using Z, Z.1 :=
  ⟪ab_measured_record_sat_l(ω,cV,V,W,cU,U,κ,μ,j,x,q) ∧ ab_measured_step_sat_l(ω,p,q,x)⟫

end

private set_predicate Ab_measured_exists_d / ab_measured_exists_m (ω cV V W cU U κ μ j p x) bound in M :=
  ⟪∃ q, Formula.satisfies_bind_closed_l[⟨ab_measured_next_m,ab_measured_next_m_freeClosed⟩]
    (q,rowₛ[q,ω,cV,V,W,cU,U,κ,μ,j,p,x])⟫

noncomputable def ab_measured_queries_l : List Lr_formula :=
  [⟨12,ab_measured_next_m,ab_measured_next_m_freeClosed⟩,
   ⟨11,ab_measured_exists_m,ab_measured_exists_m_freeClosed⟩]

set_predicate Ab_measured_low_d / ab_measured_low_m (F π i r) in M :=
  ⟪∃ p q s, esp_entry(i,p,F) ∧ esp_entry(q,p,π) ∧ eb_pair(q,r,s)⟫

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在反坍塌的像内反射整个成对后继。先取壳内见证，再将同一见证的
矩阵送回背景，得到原机器边与其高层复制。 -/
theorem ab_measured_hull_step_l {ω T β V₀ d₀ S₀ P c₀ R₀ π cV V W cU U κ μ α S i j a p x : M.Domain}
    {n} {v : Fin n → M.Domain} {Φ : List Lr_formula}
    (test : Rf_hull_d Z ω T (Φ ++ ab_measured_queries_l) v β V₀ d₀ S₀ P c₀ R₀ π)
    (hw : M.IsOmega ω) (hω : M.mem ω P)
    (mv : Smem_d I cV V W) (rankV : V_d I κ V) (regκ : M.IsRegularCardinal I κ)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (measure : Nm_measure_d κ μ)
    (params : ∀ k : Fin 7, ∃ z, Rd_entry_d z ([cV,V,W,cU,U,κ,μ].get k) π)
    (jp : M.mem j ω) (px : M.mem x P) (fx : Fn0_d ω ω x)
    (succ : M.SuccessorOf j i) (hp : ∃ z, Rd_entry_d z p π)
    (old : Ab_measured_record_d Z ω cV V W cU U κ μ i a p) :
    ∃ q, (∃ z, Rd_entry_d z q π) ∧ Ab_measured_record_d Z ω cV V W cU U κ μ j x q ∧
      Ab_measured_step_d Z ω p q x := by
  let N := smdl_structure_l I (R := R₀) test.model.1.2.1
  let η : Env M 11 := ⟨Fin.cases ω (Fin.addCases (m := 7) (n := 3)
    (fun k => [cV,V,W,cU,U,κ,μ].get k) (fun k => [j,p,x].get k)),fun _ => ω⟩
  have w := test.map.omega_l I Z hw test.transitive (v_transitive_l I test.rank) test.model test.target hω
  have nat := test.map.natural_l Z hw test.transitive (v_transitive_l I test.rank) test.model test.target hω
  have images (k : Fin 11) : ∃ y : N.Domain, Rd_entry_d y.val (η.bound k) π := by
    have h (k : Fin 11) : ∃ y, Rd_entry_d y (η.bound k) π := by
      refine Fin.cases ⟨ω,w⟩ (Fin.addCases (m := 7) (n := 3) ?_ ?_) k
      · intro k
        simpa only [η,Fin.cases_succ,Fin.addCases_left] using params k
      · intro k
        have h : ∃ y, Rd_entry_d y ([j,p,x].get k) π :=
          Fin.cases ⟨j,nat j jp⟩ (Fin.cases hp (fun l => by
            have e : l = 0 := Subsingleton.elim _ _
            subst l
            exact ⟨x,test.real_fixed_l Z hw hω px fx⟩)) k
        simpa only [η,Fin.cases_succ,Fin.addCases_right] using h
    obtain_dep ⟨y,hy⟩ := h k
    exact ⟨⟨y,test.map.1.1.input_mem_of_pairMember hy⟩,hy⟩
  obtain_dep ⟨b,bs⟩ := Classical.axiomOfChoice images
  let ρ : Env N 11 := ⟨b,fun _ => ⟨ω,hω⟩⟩
  obtain_dep ⟨q,next,step⟩ := old.step_l hZFC hw mv rankV regκ mt rankU regU measure succ fx
  have existsNext : Formula.satisfies η ab_measured_exists_m := by
    apply (Formula.satisfies_exists_iff η _).mpr
    refine ⟨q,(Formula.satisfies_bind (env := η.push q) _ _).mpr ?_⟩
    exact (Formula.closed_env_l _ ab_measured_next_m_freeClosed
      (η := η.push q) (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))))))))))).mpr
      ((ab_measured_next_sat_l Z (ρ := η.push q)).mpr ⟨next,step⟩)
  have pulled := (test.formula_l Z hw ab_measured_exists_m ab_measured_exists_m_freeClosed
    (by simp [ab_measured_queries_l]) ρ η bs).mpr existsNext
  obtain_dep ⟨q',next'⟩ := (Formula.satisfies_exists_iff ρ _).mp pulled
  obtain_dep ⟨q,_,qq⟩ := test.map.1.1.2.2 q'.val q'.property
  have im (i : Fin 12) : Rd_entry_d ((ρ.push q').bound i).val ((η.push q).bound i) π :=
    Fin.cases qq bs i
  have body : Formula.satisfies (ρ.push q') ab_measured_next_m := by
    have h := (Formula.satisfies_bind (env := ρ.push q') _ _).mp next'
    exact (Formula.closed_env_l _ ab_measured_next_m_freeClosed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))))))))))).mp h
  have next := (test.formula_l Z hw ab_measured_next_m ab_measured_next_m_freeClosed
    (by simp [ab_measured_queries_l]) (ρ.push q') (η.push q) im).mp body
  exact ⟨q,⟨q'.val,qq⟩,(ab_measured_next_sat_l Z (ρ := η.push q)).mp next⟩

/-- 对测试壳中全部实数的满枚举逐轮反射成对后继。所有实际背景记录
始终有同一反坍塌图下的原像。 -/
theorem ab_measured_hull_run_l {ω T β V₀ d₀ S₀ P c₀ R₀ π cV V W cU U κ μ α S o p E B : M.Domain}
    {n} {v : Fin n → M.Domain} {Φ : List Lr_formula}
    (test : Rf_hull_d Z ω T (Φ ++ ab_measured_queries_l) v β V₀ d₀ S₀ P c₀ R₀ π)
    (hw : M.IsOmega ω) (hω : M.mem ω P) (ho : ∀ y, ¬ M.mem y o)
    (mv : Smem_d I cV V W) (rankV : V_d I κ V) (regκ : M.IsRegularCardinal I κ)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (measure : Nm_measure_d κ μ)
    (params : ∀ k : Fin 7, ∃ z, Rd_entry_d z ([cV,V,W,cU,U,κ,μ].get k) π)
    (space : Rb_reals_d P ω B) (enum : M.IsSetFunctionFromTo I E ω B)
    (hp : ∃ z, Rd_entry_d z p π)
    (root : ∃ x, Rd_entry_d o x E ∧ Ab_measured_record_d Z ω cV V W cU U κ μ o x p) :
    ∃ D F, M.IsSetFunctionFromTo I F ω D ∧ Rd_entry_d o p F ∧
      (∀ i r, Rd_entry_d i r F → (∃ z, Rd_entry_d z r π) ∧ ∃ x, Rd_entry_d i x E ∧
        Ab_measured_record_d Z ω cV V W cU U κ μ i x r) ∧
      ∀ i j r s x, M.SuccessorOf j i → Rd_entry_d i r F → Rd_entry_d j s F → Rd_entry_d j x E →
        Ab_measured_step_d Z ω r s x := by
  let ρ : Env M 10 := ⟨fun i => [ω,cV,V,W,cU,U,κ,μ,E,π].get i,fun _ => ω⟩
  let A : BinarySchema 10 := { code := closedₛ (.conj
    (.existsE (rd_entry0_m .newest (.bound 1) (.bound 12)))
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 11))
      (ab_measured_record_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 9) (.bound 10) (.bound 2) .newest (.bound 1))))) }
  let φ : UnarySchema 12 := { code := closedₛ (.existsE (.existsE
    (.conj (KP.succ0_m (.bound 1) (.bound 4))
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 13))
        (ab_measured_step_m (.bound 5) (.bound 3) (.bound 2) .newest))))) }
  have row i r : A.denote ρ i r ↔ (∃ z, Rd_entry_d z r π) ∧ ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x r := by
    simp only [A,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,ab_measured_record_sat_l Z]
    rfl
  have move i r s : φ.denote ((ρ.push i).push r) s ↔ ∃ j x, M.SuccessorOf j i ∧
      Rd_entry_d j x E ∧ Ab_measured_step_d Z ω r s x := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      KP.succ0_sat_l Z.1,rd_entry0_sat_l Z.1,ab_measured_step_sat_l Z]
    rfl
  obtain_dep ⟨D,F,fn,first,rows,steps⟩ := ZFC.class_indexed_choice_l I hZFC A φ ρ hw ho ((row o p).mpr ⟨hp,root⟩) (by
    intro i j r hi ij old
    obtain_dep ⟨j',sc,hj⟩ := hw.1.2 i hi
    have eq := sc.eq Z.1 ij
    subst j'
    obtain_dep ⟨x,hx,jx⟩ := enum.2.2 j hj
    obtain_dep ⟨hr,a,_,before⟩ := (row i r).mp old
    obtain_dep ⟨s,hs,next,step⟩ := ab_measured_hull_step_l hZFC test hw hω mv rankV regκ mt rankU regU measure
      params hj ((space x).mp hx).1 ((space x).mp hx).2 ij hr before
    exact ⟨s,(row j s).mpr ⟨hs,x,jx,next⟩,(move i r s).mpr ⟨j,x,ij,jx,step⟩⟩)
  refine_pack ⟨D,F,fn,first,fun i r ir => (row i r).mp (rows i r ir),?_⟩
  intro i j r s x ij ir js jx
  obtain_dep ⟨j',x',ij',jx',step⟩ := (move i r s).mp (steps i j r s ij ir js)
  have eq := ij'.eq Z.1 ij
  subst j'
  exact enum.1.2 j x' x jx' jx ▸ step

/-- 把每个成对背景记录沿同一反坍塌取原像，再取原低层坐标。
这样得到的相对记录和边恰好是该测度运行的低层数据。 -/
theorem ab_measured_low_run_l {ω T β V₀ d₀ S₀ P c₀ R₀ π cV V W cU U κ μ F E B D : M.Domain}
    {n m} {v : Fin m → M.Domain} {φ : Formula 1 n} {hc : φ.FreeClosed}
    (test : Rf_hull_d Z ω T (ab_test_queries_l φ hc ++ ab_measured_queries_l) v β V₀ d₀ S₀ P c₀ R₀ π)
    (hw : M.IsOmega ω) (hω : M.mem ω P)
    {C Y S : (smdl_structure_l I (R := R₀) test.model.1.2.1).Domain}
    {θ : M.Domain} (rank : V_d I θ V) (target : Smem_d I cV V W)
    (cC : Rd_entry_d C.val cV π) (yV : Rd_entry_d Y.val V π) (sW : Rd_entry_d S.val W π)
    (space : Rb_reals_d P ω B) (enum : M.IsSetFunctionFromTo I E ω B) (onto : M.IsSetSurjectiveOnto I E ω B)
    (fn : M.IsSetFunctionFromTo I F ω D)
    (rows : ∀ i r, Rd_entry_d i r F → (∃ z, Rd_entry_d z r π) ∧ ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z ω cV V W cU U κ μ i x r)
    (steps : ∀ i j p q x, M.SuccessorOf j i → Rd_entry_d i p F → Rd_entry_d j q F → Rd_entry_d j x E →
      Ab_measured_step_d Z ω p q x) :
    ∃ H, Ab_run_d I P ω C.val Y.val S.val H ∧
      ∀ i r, Rd_entry_d i r H ↔ M.mem i ω ∧ Ab_measured_low_d F π i r := by
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => π),fun _ => ω⟩
  let ψ : BinarySchema 2 := { code := closedₛ ab_measured_low_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat i r : ψ.denote ρ i r ↔ Ab_measured_low_d F π i r := readₛ ab_measured_low_sat_l Z.1 ..
  have vt := v_transitive_l I test.rank
  have pre {p q r s : M.Domain} (qp : Rd_entry_d q p π) (ps : KPair_d M p r s) :=
    test.map.kpair_preimage_l Z hw test.transitive vt test.model test.target qp ps
  have total i (hi : M.mem i ω) : ∃ r, ψ.denote ρ i r := by
    obtain_dep ⟨p,_,ip⟩ := fn.2.2 i hi
    obtain_dep ⟨⟨q,qp⟩,_,_,r,s,ps,_⟩ := rows i p ip
    obtain_dep ⟨a,b,_,_,ab,_,_⟩ := pre qp ps
    exact ⟨a,(sat i a).mpr ⟨p,q,b,ip,qp,ab⟩⟩
  have unique i (_ : M.mem i ω) r s (hr : ψ.denote ρ i r) (hs : ψ.denote ρ i s) : r = s := by
    obtain_dep ⟨p,q,a,ip,qp,qa⟩ := (sat i r).mp hr
    obtain_dep ⟨p',q',b,ip',qp',qb⟩ := (sat i s).mp hs
    have ep := fn.1.2 i p p' ip ip'
    subst p'
    have eq := test.map.1.2 q q' p qp qp'
    subst q'
    exact (kpair_injective_l M qa qb).1
  obtain_dep ⟨H,fnH,hs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ total unique (fun i r _ hr => by
    obtain_dep ⟨p,q,_,_,qp,pair⟩ := (sat i r).mp hr
    exact (pair.mem_l M test.transitive (test.map.1.1.input_mem_of_pairMember qp)).1)
  have read i r := (hs i r).trans (and_congr_right fun _ => sat i r)
  let N := smdl_structure_l I (R := R₀) test.model.1.2.1
  let w : N.Domain := ⟨ω,hω⟩
  have fw := test.map.omega_l I Z hw test.transitive vt test.model test.target hω
  have nat := test.map.natural_l Z hw test.transitive vt test.model test.target hω
  have real {i x : M.Domain} (ix : Rd_entry_d i x E) : M.mem x P ∧ Fn0_d ω ω x :=
    (space x).mp (enum.output_mem_of_pairMember ix)
  have row i r x (ir : Rd_entry_d i r H) (ix : Rd_entry_d i x E) :
      Ab_relative_d P ω C.val Y.val S.val i x r := by
    obtain_dep ⟨hi,p,q,s,ip,qp,pair⟩ := (read i r).mp ir
    obtain_dep ⟨_,a,ia,t,u,pu,v,vr,_⟩ := rows i p ip
    obtain_dep ⟨r',s',_,_,rs,rt,_⟩ := pre qp pu
    have rr : r' = r := (kpair_injective_l M rs pair).1
    subst r'
    have ex := enum.1.2 i a x ia ix
    subst a
    let ρ : Env N 7 := ⟨fun k => [w,C,Y,S,⟨i,test.transitive ω hω i hi⟩,⟨x,(real ix).1⟩,
      ⟨r,fnH.output_mem_of_pairMember ir⟩].get k,fun _ => w⟩
    let η : Env M 7 := ⟨fun k => [ω,cV,V,W,i,x,t].get k,fun _ => ω⟩
    have im : ∀ k, Rd_entry_d (ρ.bound k).val (η.bound k) π := Fin.cases fw (Fin.cases cC
      (Fin.cases yV (Fin.cases sW (Fin.cases (nat i hi) (Fin.cases (test.real_fixed_l Z hw hω (real ix).1 (real ix).2)
        (Fin.cases rt (fun k => k.elim0)))))))
    exact (ab_relative_read_l I test.model test.transitive _ _ _ _ _ _ _).mpr
      ((test.formula_l Z hw ab_record_native_m ab_record_native_closed_l
        (by simp [ab_test_queries_l]) ρ η im).mpr
        ((ab_record_sat_l Z η _ _ _ _ _ _ _).mpr ⟨v,vr⟩))
  have move i j r s x (ij : M.SuccessorOf j i) (ir : Rd_entry_d i r H) (js : Rd_entry_d j s H)
      (jx : Rd_entry_d j x E) : Ab_relative_step_d P ω r s x := by
    obtain_dep ⟨_,p,q,a,ip,qp,pair⟩ := (read i r).mp ir
    obtain_dep ⟨_,p',q',b,jp',qp',pair'⟩ := (read j s).mp js
    obtain_dep ⟨t,A,u,B,e,K,_,pp,pp',v,v',_,_,vr,vr',step,_⟩ := steps i j p p' x ij ip jp' jx
    obtain_dep ⟨r',_,_,_,rs,rt,_⟩ := pre qp pp
    obtain_dep ⟨s',_,_,_,st,su,_⟩ := pre qp' pp'
    have er := (kpair_injective_l M rs pair).1
    have es := (kpair_injective_l M st pair').1
    subst r' s'
    let ρ : Env N 4 := ⟨fun k => [w,⟨r,fnH.output_mem_of_pairMember ir⟩,⟨s,fnH.output_mem_of_pairMember js⟩,
      ⟨x,(real jx).1⟩].get k,fun _ => w⟩
    let η : Env M 4 := ⟨fun k => [ω,t,u,x].get k,fun _ => ω⟩
    have im : ∀ k, Rd_entry_d (ρ.bound k).val (η.bound k) π := Fin.cases fw (Fin.cases rt (Fin.cases su
      (Fin.cases (test.real_fixed_l Z hw hω (real jx).1 (real jx).2) (fun k => k.elim0))))
    exact (ab_relative_step_read_l I test.model test.transitive _ _ _ _).mpr
      ((test.formula_l Z hw (ab_record_step_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (by simp -implicitDefEqProofs) (by simp [ab_test_queries_l]) ρ η im).mpr
        ((ab_record_step_sat_l Z η _ _ _ _).mpr ⟨v,v',e,K,vr,vr',step⟩))
  have base : Rf_hull_d Z ω T (ab_test_queries_l φ hc) v β V₀ d₀ S₀ P c₀ R₀ π :=
    ⟨test.rank,test.limit,fun q hq => test.reflect q (List.mem_append_left _ hq),test.target,test.model,
      test.transitive,test.count,test.map,test.seed,test.fixed,test.params⟩
  exact ⟨H,ab_relative_finish_l hZFC base hw hω rank target cC yV sW space enum onto fnH
    (fun i r ir => by
      obtain_dep ⟨x,_,ix⟩ := enum.2.2 i (fnH.input_mem_of_pairMember ir)
      exact ⟨x,ix,row i r x ir ix⟩) move,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
