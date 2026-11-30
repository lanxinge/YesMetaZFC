import YesMetaZFC.SetTheory.LargeCardinal.Iteration.HullReturn
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorRank
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 在一个实际集合中选择全部坏枝的严格下降见证 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)

private set_predicate It_bad_branch_d / it_bad_branch_m (ω T Q G b) in M using Z, Z.1 :=
  ⟪it_branch_sat_l(ω,T,b) ∧ ¬ it_wf_branch_sat_l(ω,ω,T,Q,G,b)⟫

end

section
variable (hKP : M.Models KP)

private set_predicate It_descent_row_d / it_descent_row_m (ω b Q G u) in M using hKP, hKP.1 :=
  ⟪∃ H D f v, kpair0_sat_l(u,H,v) ∧ kpair0_sat_l(v,D,f) ∧
    it_ladder_sat_l(ω,b,Q,G,H,D,f) ∧ It_climb_d(ω,f)⟫

end

/-- 严格抬高的标签是同一坏枝上的实际共尾迹。 -/
theorem It_climb_d.cofinal_l (Z : M.Models ZF) {ω T Q G B H D f : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω ω T Q G)
    (ladder : It_ladder_d ω B Q G H D f) (climb : It_climb_d ω f) :
    ∀ k, M.mem k ω → ∃ n u i x, Rd_entry_d n u f ∧ KPair_d M u i x ∧ M.mem k i := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (kpair0_m (.bound 1) (.bound 2) .newest))) }
  have sat n i : φ.denote ρ n i ↔ ∃ u x, Rd_entry_d n u f ∧ KPair_d M u i x := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]; rfl
  have ff := fn0_function_l (ZF.modelsKP Z) ladder.1
  have node {u i x} (hu : M.mem u D) (p : KPair_d M u i x) : M.mem i ω := by
    obtain ⟨j,_,y,_,c,_,X,_,R,_,q,ji,_,_⟩ := ladder.2.1 u hu
    have e := (kpair_injective_l M q p).1
    exact e ▸ (diagram.model_domain j).mpr ⟨c,ji⟩
  obtain ⟨g,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun n hn => by
      obtain ⟨u,hu,nu⟩ := ff.2.2 n hn
      obtain ⟨i,_,x,_,_,_,_,_,_,_,p,_,_,_⟩ := ladder.2.1 u hu
      exact ⟨i,(sat n i).mpr ⟨u,x,nu,p⟩⟩)
    (fun n _ i j hi hj => by
      obtain ⟨u,x,nu,p⟩ := (sat n i).mp hi
      obtain ⟨v,y,nv,q⟩ := (sat n j).mp hj
      exact (kpair_injective_l M (ff.1.2 n u v nu nv ▸ p) q).1)
    (fun n i _ hi => by
      obtain ⟨u,x,nu,p⟩ := (sat n i).mp hi
      exact node (ff.output_mem_of_pairMember nu) p)
  have labels n i (ni : Rd_entry_d n i g) := (sat n i).mp ((gs n i).mp ni).2
  have step n m i j (su : M.SuccessorOf m n) (ni : Rd_entry_d n i g) (mj : Rd_entry_d m j g) :
      M.mem i j ∧ Rd_entry_d i j T := by
    obtain ⟨u,x,nu,p⟩ := labels n i ni
    obtain ⟨v,y,mv,q⟩ := labels m j mj
    obtain ⟨i',j',x',y',p',q',lt⟩ := climb n (ff.input_mem_of_pairMember nu) m (ff.input_mem_of_pairMember mv) su u v nu mv
    have ei := (kpair_injective_l M p' p).1
    have ej := (kpair_injective_l M q' q).1
    obtain ⟨a,_,b,_,s,_,t,_,k,_,l,_,w,_,ps,qt,pair,kl,_,_⟩ := ladder.2.2 n m u v
      (ff.input_mem_of_pairMember nu) (ff.input_mem_of_pairMember mv)
      (ff.output_mem_of_pairMember nu) (ff.output_mem_of_pairMember mv) su nu mv
    have ea := (kpair_injective_l M ps p).1
    have eb := (kpair_injective_l M qt q).1
    exact ⟨ei ▸ ej ▸ lt,diagram.map_bound_l Z (show It_map_d G i j l from ⟨k,ea ▸ eb ▸ pair,kl⟩)⟩
  intro k hk
  obtain ⟨n,i,ni,ki⟩ := (it_cofinal_trace_l Z hw diagram.order gf step).1 k hk
  obtain ⟨u,x,nu,p⟩ := labels n i ni
  exact ⟨n,u,i,x,nu,p,ki⟩

/-- 原树的全部坏枝与下降链由同一个实际函数配对。 -/
def It_bad_table_d (Z : M.Models ZF) (ω T Q G : M.Domain) : Prop :=
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ B C F V,
      (∀ b, M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b) ∧
      M.IsSetFunctionFromTo I F B C ∧ M.TransitiveSet V ∧ M.mem B V ∧ M.mem C V ∧ M.mem F V ∧
      ∀ b u, Rd_entry_d b u F → ∃ H D f v, KPair_d M u H v ∧ KPair_d M v D f ∧
        M.mem H V ∧ M.mem D V ∧ M.mem f V ∧ It_ladder_d ω b Q G V D f ∧ It_climb_d ω f ∧
        ∀ k, M.mem k ω → ∃ n u i x, Rd_entry_d n u f ∧ KPair_d M u i x ∧ M.mem k i

/-- 对全部实际坏枝一次选择严格提高结点的下降链。统一传递界包含原表、每条
    下降图及其比较见证，枝和行的编号都使用原树的实际对象。 -/
theorem it_bad_branch_table_l (CM : M.Models ZFC) {ω T Q G : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω T Q G)
    (members : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R) :
    It_bad_table_d (ZFC.models_zf_l CM) ω T Q G := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let hKP := ZF.modelsKP Z
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z ω
  let ρ : Env M 4 := ⟨fun i => [G,Q,T,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := { code := closedₛ it_bad_branch_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b :=
    readₛ it_bad_branch_sat_l Z (ρ.push b) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨B,bs⟩ := ZF.separation_exists_d Z φ ρ P
  have bad b : M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b := by
    refine (bs b).trans ⟨fun h => (sat b).mp h.2,fun h => ⟨(power b).mpr h.1.subset,(sat b).mpr h⟩⟩
  let η : Env M 3 := ⟨fun i => [G,Q,ω].get i,fun _ => ω⟩
  let ψ : BinarySchema 3 := { code := closedₛ it_descent_row_m (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest }
  have decode b u : ψ.denote η b u ↔ ∃ H D f v, KPair_d M u H v ∧ KPair_d M v D f ∧
      It_ladder_d ω b Q G H D f ∧ It_climb_d ω f :=
    readₛ it_descent_row_sat_l hKP ((η.push b).push u) (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest
  have total b (hb : M.mem b B) : ∃ u, ψ.denote η b u := by
    obtain ⟨branch,no⟩ := (bad b).mp hb
    obtain ⟨n,_,hn⟩ := hw.1.1
    obtain ⟨i,hi,_⟩ := branch.cofinal n hn
    obtain ⟨L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl⟩ := it_branch_data_l Z hw diagram branch ⟨i,hi⟩
    have ill : It_ill_branch_d Z ω ω T Q G b :=
      ⟨branch,L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl,
        fun wf => no ⟨branch,L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl,wf⟩⟩
    obtain ⟨H₀,D,f,witness,strict⟩ := ill.climb_l Z hw diagram.order (ZFC.dc_l I CM hw) members
    obtain ⟨v,pv⟩ := I.total D f
    obtain ⟨u,pu⟩ := I.total H₀ v
    exact ⟨u,(decode b u).mpr ⟨H₀,D,f,v,pu,pv,witness,strict⟩⟩
  obtain ⟨C,F,ff,read⟩ := ZFC.collect_choice_l I CM ψ η B total
  obtain ⟨P₀,hP₀⟩ := KP.exists_pair hKP B C
  obtain ⟨U,hU⟩ := KP.exists_pair hKP P₀ F
  obtain ⟨V,tV,uV,_⟩ := ZF.tc_exists_l I Z U
  have pV := tV U uV P₀ ((hU P₀).mpr (.inl rfl))
  have bV := tV P₀ pV B ((hP₀ B).mpr (.inl rfl))
  have cV := tV P₀ pV C ((hP₀ C).mpr (.inr rfl))
  have fV := tV U uV F ((hU F).mpr (.inr rfl))
  refine ⟨B,C,F,V,bad,ff,tV,bV,cV,fV,?_⟩
  intro b u bu
  obtain ⟨H,D,f,v,pu,pv,witness,strict⟩ := (decode b u).mp (read b u bu)
  have uV := tV C cV u (ff.output_mem_of_pairMember bu)
  obtain ⟨hV,vV⟩ := pu.mem_l M tV uV
  obtain ⟨dV,fV⟩ := pv.mem_l M tV vV
  refine ⟨H,D,f,v,pu,pv,hV,dV,fV,⟨witness.1,?_,?_⟩,strict,strict.cofinal_l Z hw diagram witness⟩
  · intro a ha
    obtain ⟨i,hi,x,hx,c,hc,Y,hY,R,hR,p,entry,code,hxY⟩ := witness.2.1 a ha
    exact ⟨i,hi,x,tV H hV x hx,c,tV H hV c hc,Y,tV H hV Y hY,R,tV H hV R hR,p,entry,code,hxY⟩
  · intro n m a c hn hm ha hc su na mc
    obtain ⟨i,hi,j,hj,x,hx,y,hy,k,hk,g,hg,z,hz,pa,pc,pk,kg,xz,yz⟩ := witness.2.2 n m a c hn hm ha hc su na mc
    exact ⟨i,tV H hV i hi,j,tV H hV j hj,x,tV H hV x hx,y,tV H hV y hy,k,tV H hV k hk,
      g,tV H hV g hg,z,tV H hV z hz,pa,pc,pk,kg,xz,yz⟩

end YesMetaZFC.SetTheory.LargeCardinal
