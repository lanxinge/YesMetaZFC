import YesMetaZFC.SetTheory.LargeCardinal.Iteration.HullReturn
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchVectorRank
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.Model.SetTheory.Relations.RankImage
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

section _merged_0_BadBranchTable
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
    obtain_dep ⟨j,_,y,_,c,_,X,_,R,_,q,ji,_,_⟩ := ladder.2.1 u hu
    have e := (kpair_injective_l M q p).1
    exact e ▸ (diagram.model_domain j).mpr ⟨c,ji⟩
  obtain_dep ⟨g,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun n hn => by
      obtain_dep ⟨u,hu,nu⟩ := ff.2.2 n hn
      obtain_dep ⟨i,_,x,_,_,_,_,_,_,_,p,_,_,_⟩ := ladder.2.1 u hu
      exact ⟨i,(sat n i).mpr ⟨u,x,nu,p⟩⟩)
    (fun n _ i j hi hj => by
      obtain_dep ⟨u,x,nu,p⟩ := (sat n i).mp hi
      obtain_dep ⟨v,y,nv,q⟩ := (sat n j).mp hj
      exact (kpair_injective_l M (ff.1.2 n u v nu nv ▸ p) q).1)
    (fun n i _ hi => by
      obtain_dep ⟨u,x,nu,p⟩ := (sat n i).mp hi
      exact node (ff.output_mem_of_pairMember nu) p)
  have labels n i (ni : Rd_entry_d n i g) := (sat n i).mp ((gs n i).mp ni).2
  have step n m i j (su : M.SuccessorOf m n) (ni : Rd_entry_d n i g) (mj : Rd_entry_d m j g) :
      M.mem i j ∧ Rd_entry_d i j T := by
    obtain_dep ⟨u,x,nu,p⟩ := labels n i ni
    obtain_dep ⟨v,y,mv,q⟩ := labels m j mj
    obtain_dep ⟨i',j',x',y',p',q',lt⟩ := climb n (ff.input_mem_of_pairMember nu) m (ff.input_mem_of_pairMember mv) su u v nu mv
    have ei := (kpair_injective_l M p' p).1
    have ej := (kpair_injective_l M q' q).1
    obtain_dep ⟨a,_,b,_,s,_,t,_,k,_,l,_,w,_,ps,qt,pair,kl,_,_⟩ := ladder.2.2 n m u v
      (ff.input_mem_of_pairMember nu) (ff.input_mem_of_pairMember mv)
      (ff.output_mem_of_pairMember nu) (ff.output_mem_of_pairMember mv) su nu mv
    have ea := (kpair_injective_l M ps p).1
    have eb := (kpair_injective_l M qt q).1
    exact ⟨ei ▸ ej ▸ lt,diagram.map_bound_l Z (show It_map_d G i j l from ⟨k,ea ▸ eb ▸ pair,kl⟩)⟩
  intro k hk
  obtain_dep ⟨n,i,ni,ki⟩ := (it_cofinal_trace_l Z hw diagram.order gf step).1 k hk
  obtain_dep ⟨u,x,nu,p⟩ := labels n i ni
  exact_pack ⟨n,u,i,x,nu,p,ki⟩

/-- 原树的全部坏枝与下降链由同一个实际函数配对。 -/
noncomputable def It_bad_table_d (Z : M.Models ZF) (ω T Q G : M.Domain) : Prop :=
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
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z ω
  let ρ : Env M 4 := ⟨fun i => [G,Q,T,ω].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := { code := closedₛ it_bad_branch_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b :=
    readₛ it_bad_branch_sat_l Z (ρ.push b) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨B,bs⟩ := ZF.separation_exists_d Z φ ρ P
  have bad b : M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b := by
    refine (bs b).trans ⟨fun h => (sat b).mp h.2,fun h => ⟨(power b).mpr h.1.subset,(sat b).mpr h⟩⟩
  let η : Env M 3 := ⟨fun i => [G,Q,ω].get i,fun _ => ω⟩
  let ψ : BinarySchema 3 := { code := closedₛ it_descent_row_m (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest }
  have decode b u : ψ.denote η b u ↔ ∃ H D f v, KPair_d M u H v ∧ KPair_d M v D f ∧
      It_ladder_d ω b Q G H D f ∧ It_climb_d ω f :=
    readₛ it_descent_row_sat_l hKP ((η.push b).push u) (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest
  have total b (hb : M.mem b B) : ∃ u, ψ.denote η b u := by
    obtain_dep ⟨branch,no⟩ := (bad b).mp hb
    obtain_dep ⟨n,_,hn⟩ := hw.1.1
    obtain_dep ⟨i,hi,_⟩ := branch.cofinal n hn
    obtain_dep ⟨L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl⟩ := it_branch_data_l Z hw diagram branch ⟨i,hi⟩
    have ill : It_ill_branch_d Z ω ω T Q G b :=
      ⟨branch,L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl,
        fun wf => no ⟨branch,L,A,p,H,R,q,c,C,S,ls,system,elem,limit,mdl,wf⟩⟩
    obtain_dep ⟨H₀,D,f,witness,strict⟩ := ill.climb_l Z hw diagram.order (ZFC.dc_l I CM hw) members
    obtain_dep ⟨v,pv⟩ := I.total D f
    obtain_dep ⟨u,pu⟩ := I.total H₀ v
    exact ⟨u,(decode b u).mpr ⟨H₀,D,f,v,pu,pv,witness,strict⟩⟩
  obtain_dep ⟨C,F,ff,read⟩ := ZFC.collect_choice_l I CM ψ η B total
  obtain ⟨P₀,hP₀⟩ := KP.exists_pair hKP B C
  obtain_dep ⟨U,hU⟩ := KP.exists_pair hKP P₀ F
  obtain_dep ⟨V,tV,uV,_⟩ := ZF.tc_exists_l I Z U
  have pV := tV U uV P₀ ((hU P₀).mpr (.inl rfl))
  have bV := tV P₀ pV B ((hP₀ B).mpr (.inl rfl))
  have cV := tV P₀ pV C ((hP₀ C).mpr (.inr rfl))
  have fV := tV U uV F ((hU F).mpr (.inr rfl))
  refine_pack ⟨B,C,F,V,bad,ff,tV,bV,cV,fV,?_⟩
  intro b u bu
  obtain_dep ⟨H,D,f,v,pu,pv,witness,strict⟩ := (decode b u).mp (read b u bu)
  have uV := tV C cV u (ff.output_mem_of_pairMember bu)
  obtain_dep ⟨hV,vV⟩ := pu.mem_l M tV uV
  obtain_dep ⟨dV,fV⟩ := pv.mem_l M tV vV
  refine_pack ⟨H,D,f,v,pu,pv,hV,dV,fV,⟨witness.1,?_,?_⟩,strict,strict.cofinal_l Z hw diagram witness⟩
  · intro a ha
    obtain_dep ⟨i,hi,x,hx,c,hc,Y,hY,R,hR,p,entry,code,hxY⟩ := witness.2.1 a ha
    exact_pack ⟨i,hi,x,tV H hV x hx,c,tV H hV c hc,Y,tV H hV Y hY,R,tV H hV R hR,p,entry,code,hxY⟩
  · intro n m a c hn hm ha hc su na mc
    obtain_dep ⟨i,hi,j,hj,x,hx,y,hy,k,hk,g,hg,z,hz,pa,pc,pk,kg,xz,yz⟩ := witness.2.2 n m a c hn hm ha hc su na mc
    exact_pack ⟨i,tV H hV i hi,j,tV H hV j hj,x,tV H hV x hx,y,tV H hV y hy,k,tV H hV k hk,
      g,tV H hV g hg,z,tV H hV z hz,pa,pc,pk,kg,xz,yz⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_BadBranchTable

section _merged_1_BranchOrdinalRank
/-! # 复制模型中下降元素的实际序数高度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def it_rank_hit_m {n} (x α : Term n) : Formula 1 n :=
  .existsE (.conj (v_sigma_m α.weaken .newest) (.mem x.weaken .newest))

private noncomputable def it_rank_at_m {n} (x α : Term n) : Formula 1 n :=
  .conj (it_rank_hit_m x α) (Formula.forallMem α (.neg (it_rank_hit_m x.weaken .newest)))

private noncomputable def it_rank_cover_m : Formula 1 1 :=
  .forallE (.existsE (it_rank_hit_m (.bound 1) .newest))

@[simp] private theorem it_rank_hit_closed_l {n} (x α : Term n) (hx : x.freeSupport = []) (ha : α.freeSupport = []) :
    (it_rank_hit_m x α).FreeClosed := by
  exact ⟨v_sigma_m_freeClosed _ _ (by simpa using ha) rfl,by simpa [Definitional.Formula.FreeClosed] using hx⟩

private theorem it_rank_at_closed_l : (it_rank_at_m (.bound 1 : Term 2) .newest).FreeClosed := by
  exact ⟨it_rank_hit_closed_l _ _ rfl rfl,⟨⟨rfl,rfl⟩,it_rank_hit_closed_l _ _ rfl rfl⟩⟩

private theorem it_rank_cover_closed_l : it_rank_cover_m.FreeClosed := by
  exact it_rank_hit_closed_l _ _ rfl rfl

private noncomputable def It_rank_hit_d (X x α : M.Domain) : Prop :=
  ∃ V, M.mem V X ∧ Vr_d X α V ∧ M.mem x V

/-- 元素首次出现的相对秩层。该高度比通常的集合秩大一，仍严格保持成员下降。 -/
noncomputable def It_rank_at_d (X x α : M.Domain) : Prop :=
  It_rank_hit_d X x α ∧ ∀ β, M.mem β α → ¬ It_rank_hit_d X x β

include Z in
private theorem it_rank_hit_sat_l {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) {n} (ρ : Env (rt_model_l X nx) n) (x α : Term n) :
    Formula.satisfies ρ (it_rank_hit_m x α) ↔ It_rank_hit_d X (x.eval ρ).val (α.eval ρ).val := by
  simp only [it_rank_hit_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    vr_sat_l (ZF.modelsKP Z) tr nx,Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨V,hV,hx⟩ => ⟨V.val,V.property,hV,hx⟩,fun ⟨V,hVX,hV,hx⟩ => ⟨⟨V,hVX⟩,hV,hx⟩⟩

include Z in
private theorem it_rank_at_sat_l {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (ρ : Env (rt_model_l X nx) 2) :
    Formula.satisfies ρ (it_rank_at_m (.bound 1) .newest) ↔ It_rank_at_d X (ρ.bound 1).val (ρ.bound 0).val := by
  simp only [it_rank_at_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,
    it_rank_hit_sat_l Z tr nx,Definitional.Term.eval_weaken]
  exact and_congr_right fun _ => ⟨fun h β hb => h ⟨β,tr _ (ρ.bound 0).property _ hb⟩ hb,
    fun h β hb => h β.val hb⟩

include Z in
private theorem it_rank_cover_sat_l {X : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (ρ : Env (rt_model_l X nx) 1) :
    Formula.satisfies ρ it_rank_cover_m ↔ ∀ x, M.mem x X → ∃ α, M.mem α X ∧ It_rank_hit_d X x α := by
  simp only [it_rank_cover_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,it_rank_hit_sat_l Z tr nx]
  constructor
  · intro h x hx
    obtain ⟨α,ha⟩ := h ⟨x,hx⟩
    exact ⟨α.val,α.property,ha⟩
  · intro h x
    obtain_dep ⟨α,hα,ha⟩ := h x.val x.property
    exact ⟨⟨α,hα⟩,ha⟩

private set_predicate It_rank_hit_code_d / it_rank_hit_code_m (X R x α) in M using I :=
  ⟪∃ V, rr_rank_sat_l(X,R,α,V) ∧ x ∈ V⟫

private theorem it_rank_hit_code_l {c X R x α : M.Domain} (m : Smem_d I c X R) (tr : M.TransitiveSet X) :
    It_rank_hit_code_d Z X R x α ↔ M.mem α X ∧ It_rank_hit_d X x α := by
  constructor
  · rintro ⟨V,h,hx⟩
    obtain_dep ⟨ha,hV,hf⟩ := h
    exact ⟨ha,V,hV,(rr_rank_mem_l I (ZF.modelsKP Z) m tr ha hV).mp ⟨ha,hV,hf⟩,hx⟩
  · rintro ⟨ha,V,hV,rank,hx⟩
    exact ⟨V,(rr_rank_mem_l I (ZF.modelsKP Z) m tr ha hV).mpr rank,hx⟩

private theorem it_rank_at_exists_l {c X R x α : M.Domain} (m : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ha : M.mem α X) (hit : It_rank_hit_d X x α) : ∃ a, M.mem a X ∧ It_rank_at_d X x a := by
  let ρ : Env M 3 := ⟨Fin.cases x (Fin.cases R (fun _ => X)),fun _ => x⟩
  let φ : UnarySchema 3 := {code := closedₛ it_rank_hit_code_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat a : φ.denote ρ a ↔ M.mem a X ∧ It_rank_hit_d X x a := by
    apply (UnarySchema.read_open _ _ ρ a).trans
    exact (it_rank_hit_code_sat_l Z (ρ.push a) ..).trans (it_rank_hit_code_l Z m tr)
  have oa : M.IsOrdinal α := hit.elim fun _ h => h.2.1.ordinal_l h.1
  obtain_dep ⟨a,_,ha',least⟩ := ZF.ordinal_min_l Z φ ρ oa ((sat α).mpr ⟨ha,hit⟩)
  obtain_dep ⟨hax,h⟩ := (sat a).mp ha'
  exact ⟨a,hax,h,fun b hb hit => least b hb ((sat b).mpr ⟨tr a hax b hb,hit⟩)⟩

/-- 对相对层做截断，读出任一成员更早出现的证据。 -/
theorem It_rank_at_d.member_l {ω c X R x y a b : M.Domain} (hw : M.IsOmega ω)
    (m : Smem_d I c X R) (tr : M.TransitiveSet X) (theory : Sc_theory_d I ω X R)
    (hx : It_rank_at_d X x a) (hy : It_rank_at_d X y b) (yx : M.mem y x) : M.mem b a := by
  obtain_dep ⟨⟨V,hV,⟨B,F,hB,hF,cert⟩,xV⟩,_⟩ := hx
  obtain_dep ⟨β,hβ,U,hU,edge,sub⟩ := ((cert x (tr V hV x xV)).2.2.2).mp xV
  have hit : It_rank_hit_d X y β := ⟨U,tr B hB U hU,sc_rank_stage_l Z hw tr m theory hV hB hF cert hβ edge,sub y yx⟩
  obtain_dep ⟨W,hW,rW,_⟩ := hy.1
  have oa := (cert V hV).1
  rcases (rW.ordinal_l hW).trichotomy Z.1 (oa.mem hβ) (KP.difference_exists_d (ZF.modelsKP Z))
    (KP.intersection_exists_d (ZF.modelsKP Z) b β) with eq | lt | gt
  · exact (Z.1.eq_of_same_members b β eq).symm ▸ hβ
  · exact oa.transitive β hβ b lt
  · exact (hy.2 β gt hit).elim

include Z in
theorem It_rank_at_d.unique_l {X x a b : M.Domain} (ha : It_rank_at_d X x a) (hb : It_rank_at_d X x b) : a = b := by
  obtain_dep ⟨A,hA,ra,_⟩ := ha.1
  obtain_dep ⟨B,hB,rb,_⟩ := hb.1
  rcases (ra.ordinal_l hA).trichotomy Z.1 (rb.ordinal_l hB) (KP.difference_exists_d (ZF.modelsKP Z))
    (KP.intersection_exists_d (ZF.modelsKP Z) a b) with eq | lt | gt
  · exact Z.1.eq_of_same_members a b eq
  · exact (hb.2 a lt ha.1).elim
  · exact (ha.2 b gt hb.1).elim

/-- 规则性只用于根秩层。全部元素的相对秩覆盖是同一个一阶句子，沿实际复制腿送入工作模型。 -/
theorem it_rank_cover_image_l {ω c X R d Y S j η : M.Domain} (hw : M.IsOmega ω)
    (hη : M.IsLimitOrdinal η) (rank : V_d I η X) (m : Smem_d I c X R) (n : Smem_d I d Y S)
    (tr : M.TransitiveSet Y) (map : Smap_d I ω c d X Y j) :
    ∀ x, M.mem x Y → ∃ a, M.mem a Y ∧ It_rank_at_d Y x a := by
  obtain_dep ⟨v,hv⟩ := m.1.2.1
  obtain_dep ⟨w,_,vw⟩ := map.1.1.2.2 v hv
  have root : Rr_truth_d I X R it_rank_cover_m (fun _ : Fin 1 => v) := by
    let nx : Nonempty {t // M.mem t X} := ⟨⟨v,hv⟩⟩
    let ρ : Env (rt_model_l X nx) 1 := ⟨fun _ => ⟨v,hv⟩,fun _ => ⟨v,hv⟩⟩
    refine ⟨fun _ => hv,(smem_formula_l I m nx it_rank_cover_m ρ).mp ((it_rank_cover_sat_l Z (v_transitive_l I rank) nx ρ).mpr ?_)⟩
    intro x hx
    obtain_dep ⟨a,V,ha,rV,xV⟩ := (ZF.v_unfold_l I Z rank x).mp hx
    obtain_dep ⟨b,hb,ab⟩ := hη.2.2 a ha
    obtain_dep ⟨U,rU⟩ := ZF.v_exists_l I Z (hη.1.mem hb)
    obtain_dep ⟨B,F,hB,hF,cert,_⟩ := vr_source_l Z rank hη hb rU
    exact_pack ⟨b,ZF.v_ordinal_mem_l I Z rank hb,U,ZF.v_mem_l I Z rU rank hb,⟨B,F,hB,hF,fun t _ => cert t⟩,
      (ZF.v_unfold_l I Z rU x).mpr ⟨a,V,ab,rV,xV⟩⟩
  obtain_dep ⟨hm,sat⟩ := root.map_l I Z hw m.1 n.1 map it_rank_cover_closed_l (w := fun _ => w) (fun _ => vw)
  let ny : Nonempty {t // M.mem t Y} := ⟨⟨w,hm 0⟩⟩
  let τ : Env (rt_model_l Y ny) 1 := ⟨fun i => ⟨w,hm i⟩,fun _ => ⟨w,hm 0⟩⟩
  have cover := (it_rank_cover_sat_l Z tr ny τ).mp ((smem_formula_l I n ny it_rank_cover_m τ).mpr sat)
  intro x hx
  obtain_dep ⟨a,ha,hit⟩ := cover x hx
  exact it_rank_at_exists_l Z n tr ha hit

/-- 实际初等图把原相对秩映到像的相对秩。等式读自同一个首次出现公式。 -/
theorem it_rank_at_map_l {ω c X R d Y S j x y a : M.Domain} (hw : M.IsOmega ω)
    (m : Smem_d I c X R) (n : Smem_d I d Y S) (tr : M.TransitiveSet X) (tr' : M.TransitiveSet Y)
    (map : Smap_d I ω c d X Y j) (xy : Rd_entry_d x y j) (ha : M.mem a X)
    (rank : It_rank_at_d X x a) : ∃ b, Rd_entry_d a b j ∧ It_rank_at_d Y y b := by
  obtain_dep ⟨b,_,ab⟩ := map.1.1.2.2 a ha
  have hx := map.1.1.input_mem_of_pairMember xy
  let v : Fin 2 → M.Domain := Fin.cases a (fun _ => x)
  let hv : ∀ i, M.mem (v i) X := Fin.cases ha (fun _ => hx)
  let φ := it_rank_at_m (.bound 1 : Term 2) .newest
  have own : Rr_truth_d I X R φ v := by
    let nx : Nonempty {t // M.mem t X} := ⟨⟨a,ha⟩⟩
    let ρ : Env (rt_model_l X nx) 2 := ⟨fun i => ⟨v i,hv i⟩,fun _ => ⟨a,ha⟩⟩
    exact ⟨hv,(smem_formula_l I m nx φ ρ).mp ((it_rank_at_sat_l Z tr nx ρ).mpr rank)⟩
  let w : Fin 2 → M.Domain := Fin.cases b (fun _ => y)
  obtain_dep ⟨h,sat⟩ := own.map_l I Z hw m.1 n.1 map it_rank_at_closed_l
    (w := w) (Fin.cases ab (fun _ => xy))
  let ny : Nonempty {t // M.mem t Y} := ⟨⟨b,h 0⟩⟩
  let τ : Env (rt_model_l Y ny) 2 := ⟨fun i => ⟨w i,h i⟩,fun _ => ⟨b,h 0⟩⟩
  exact ⟨b,ab,(it_rank_at_sat_l Z tr' ny τ).mp ((smem_formula_l I n ny φ τ).mpr sat)⟩

private set_predicate It_ord_tag_d / it_ord_tag_m (Q u v) in M using Z, Z.1 :=
  ⟪∃ i x a c X R, kpair0_sat_l(u,i,x) ∧ kpair0_sat_l(v,i,a) ∧ rd_entry0_sat_l(i,c,Q) ∧
    kpair0_sat_l(c,X,R) ∧ It_rank_hit_code_d(X,R,x,a) ∧ ∀ β ∈ a, ¬ It_rank_hit_code_d(X,R,x,β)⟫

/-- 保留实际枝上的原标签；在较晚结点比较实际初等像和严格较小的序数。 -/
noncomputable def It_ordinal_trace_d (ω B Q G f : M.Domain) : Prop :=
  (∃ A, Fn0_d ω A f) ∧
  (∀ n u, Rd_entry_d n u f → ∃ i a c X R, M.mem i B ∧ KPair_d M u i a ∧ M.IsOrdinal a ∧
    Rd_entry_d i c Q ∧ KPair_d M c X R ∧ M.mem a X) ∧
  (∀ k, M.mem k ω → ∃ n u i a, Rd_entry_d n u f ∧ KPair_d M u i a ∧ M.mem k i) ∧
  ∀ n m u v, M.SuccessorOf m n → Rd_entry_d n u f → Rd_entry_d m v f →
    ∃ i j a b g a', KPair_d M u i a ∧ KPair_d M v j b ∧ M.mem i j ∧
      It_map_d G i j g ∧ Rd_entry_d a a' g ∧ M.mem b a'

private set_predicate existing It_ordinal_trace_d / it_ordinal_trace_m (ω B Q G f) in M
    using (ZF.modelsKP Z), Z.1 :=
  ⟪(∃ A, Fn0_d(ω,A,f)) ∧
    (∀ n u, rd_entry0_sat_l(n,u,f) → ∃ i a c X R, i ∈ B ∧ kpair0_sat_l(u,i,a) ∧
      Formula.satisfies_isOrdinal_iff(a) ∧ rd_entry0_sat_l(i,c,Q) ∧ kpair0_sat_l(c,X,R) ∧ a ∈ X) ∧
    (∀ k ∈ ω, ∃ n u i a, rd_entry0_sat_l(n,u,f) ∧ kpair0_sat_l(u,i,a) ∧ k ∈ i) ∧
    ∀ n m u v, KP.succ0_sat_l(m,n) → rd_entry0_sat_l(n,u,f) → rd_entry0_sat_l(m,v,f) →
      ∃ i j a b g a', kpair0_sat_l(u,i,a) ∧ kpair0_sat_l(v,j,b) ∧ i ∈ j ∧
        it_map_sat_l(G,i,j,g) ∧ rd_entry0_sat_l(a,a',g) ∧ b ∈ a'⟫

/-- 逐项保留原共尾标签，把成员下降译为同一原边上的严格序数下降。 -/
theorem It_ladder_d.ordinal_l {ω T Q G B H D f : M.Domain} (hw : M.IsOmega ω)
    (diagram : It_diagram_d I ω ω T Q G)
    (model : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R ∧ M.TransitiveSet X ∧
      Sc_theory_d I ω X R ∧ ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a)
    (ladder : It_ladder_d ω B Q G H D f) (climb : It_climb_d ω f) : ∃ g, It_ordinal_trace_d ω B Q G g := by
  let ff := fn0_function_l (ZF.modelsKP Z) ladder.1
  have data {i c X R} (hc : Rd_entry_d i c Q) (hp : KPair_d M c X R) :
      Smem_d I c X R ∧ M.TransitiveSet X ∧ Sc_theory_d I ω X R ∧
        ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a := by
    obtain_dep ⟨X₀,R₀,h,rest⟩ := model i c hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h.1.1 hp
    exact ⟨h,rest⟩
  have rank {i c X R x a} (hc : Rd_entry_d i c Q) (p : KPair_d M c X R) :
      (It_rank_hit_code_d Z X R x a ∧ ∀ β, M.mem β a → ¬ It_rank_hit_code_d Z X R x β) ↔
      M.mem a X ∧ It_rank_at_d X x a := by
    obtain_dep ⟨m,tr,_⟩ := data hc p
    have h (β : M.Domain) := it_rank_hit_code_l Z m tr (x := x) (α := β)
    exact ⟨fun ⟨a₀,least⟩ => by
      obtain_dep ⟨ha,r⟩ := (h a).mp a₀
      exact ⟨ha,r,fun b hb low => least b hb ((h b).mpr ⟨tr a ha b hb,low⟩)⟩,
      fun ⟨ha,r,least⟩ => ⟨(h a).mpr ⟨ha,r⟩,fun b hb low => least b hb ((h b).mp low).2⟩⟩
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => Q),fun _ => f⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (it_ord_tag_m (.bound 4) .newest (.bound 1)))}
  have sat n v : φ.denote ρ n v ↔ ∃ u i x a c X R,
      Rd_entry_d n u f ∧ KPair_d M u i x ∧ KPair_d M v i a ∧ Rd_entry_d i c Q ∧
      KPair_d M c X R ∧ M.mem a X ∧ It_rank_at_d X x a := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,it_ord_tag_sat_l Z,It_ord_tag_d]
    constructor
    · rintro ⟨u,nu,i,x,a,c,X,R,up,vp,hc,cp,h,least⟩
      obtain_dep ⟨ha,r⟩ := (rank hc cp).mp ⟨h,least⟩
      exact_pack ⟨u,i,x,a,c,X,R,nu,up,vp,hc,cp,ha,r⟩
    · rintro ⟨u,i,x,a,c,X,R,nu,up,vp,hc,cp,ha,r⟩
      obtain_dep ⟨h,least⟩ := (rank hc cp).mpr ⟨ha,r⟩
      exact_pack ⟨u,nu,i,x,a,c,X,R,up,vp,hc,cp,h,least⟩
  have total n (hn : M.mem n ω) : ∃ v, φ.denote ρ n v := by
    obtain_dep ⟨u,hu,nu⟩ := ff.2.2 n hn
    obtain_dep ⟨i,_,x,_,c,_,X,_,R,_,p,hc,code,hx⟩ := ladder.2.1 u hu
    obtain_dep ⟨a,ha,ra⟩ := (data hc code).2.2.2 x hx
    obtain_dep ⟨v,vp⟩ := (I).total i a
    exact ⟨v,(sat n v).mpr ⟨u,i,x,a,c,X,R,nu,p,vp,hc,code,ha,ra⟩⟩
  have unique n v w (hv : φ.denote ρ n v) (hw : φ.denote ρ n w) : v = w := by
    obtain_dep ⟨u,i,x,a,c,X,R,nu,up,vp,hc,cp,_,ra⟩ := (sat n v).mp hv
    obtain_dep ⟨s,j,y,b,d,Y,S,ns,sp,wp,hd,dp,_,rb⟩ := (sat n w).mp hw
    have eq := ff.1.2 n u s nu ns
    subst s
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M up sp
    have eq := diagram.model_function.2 i c d hc hd
    subst d
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp dp
    have eq := It_rank_at_d.unique_l Z ra rb
    subst b
    exact (I).unique vp wp
  obtain_dep ⟨A,range⟩ := ZF.exists_functionalImage Z φ ρ ω total unique
  obtain_dep ⟨g,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ total (fun n _ => unique n)
    (fun n v hn hv => (range v).mpr ⟨n,hn,hv⟩)
  have read {n v} (h : Rd_entry_d n v g) := (sat n v).mp ((gs n v).mp h).2
  refine ⟨g,⟨A,fn0_of_function_l (ZF.modelsKP Z) gf⟩,?_,?_,?_⟩
  · intro n v nv
    obtain_dep ⟨u,i,x,a,c,X,R,nu,up,vp,hc,cp,ha,ra⟩ := read nv
    obtain_dep ⟨j,hj,y,_,_,_,_,_,_,_,p,_,_,_⟩ := ladder.2.1 u (ff.output_mem_of_pairMember nu)
    obtain_dep ⟨U,hU,rU,_⟩ := ra.1
    exact_pack ⟨i,a,c,X,R,(kpair_injective_l M p up).1 ▸ hj,vp,rU.ordinal_l hU,hc,cp,ha⟩
  · intro k hk
    obtain_dep ⟨n,u,i,x,nu,p,ki⟩ := climb.cofinal_l Z hw diagram ladder k hk
    obtain_dep ⟨v,_,nv⟩ := gf.2.2 n (ff.input_mem_of_pairMember nu)
    obtain_dep ⟨u',j,_,a,_,_,_,nu',p',vp,_,_,_,_⟩ := read nv
    have eq := (kpair_injective_l M (ff.1.2 n u u' nu nu' ▸ p) p').1
    exact_pack ⟨n,v,j,a,nv,vp,eq ▸ ki⟩
  · intro n m v w su nv mw
    obtain_dep ⟨u,i,x,a,c,X,R,nu,up,vp,hc,cp,ha,ra⟩ := read nv
    obtain_dep ⟨t,j,y,b,d,Y,S,mt,tp,wp,hd,dp,_,rb⟩ := read mw
    have hn := ff.input_mem_of_pairMember nu
    have hm := ff.input_mem_of_pairMember mt
    obtain_dep ⟨i₀,j₀,x₀,y₀,up₀,tp₀,lt⟩ := climb n hn m hm su u t nu mt
    obtain_dep ⟨ei,ex⟩ := kpair_injective_l M up₀ up
    obtain_dep ⟨ej,ey⟩ := kpair_injective_l M tp₀ tp
    subst i₀ j₀ x₀ y₀
    obtain_dep ⟨i',_,j',_,x',_,y',_,q,_,l,_,z,_,up',tp',ql,qg,xz,yz⟩ := ladder.2.2 n m u t hn hm
      (ff.output_mem_of_pairMember nu) (ff.output_mem_of_pairMember mt) su nu mt
    obtain_dep ⟨ei,ex⟩ := kpair_injective_l M up' up
    obtain_dep ⟨ej,ey⟩ := kpair_injective_l M tp' tp
    subst i' j' x' y'
    have hg : It_map_d G i j l := ⟨q,ql,qg⟩
    obtain_dep ⟨m₁,tr₁,_,_⟩ := data hc cp
    obtain_dep ⟨m₂,tr₂,theory₂,_⟩ := data hd dp
    have map := diagram.elementary i j l c X R d Y S hg hc hd m₁.1 m₂.1
    obtain_dep ⟨a',aa,r'⟩ := it_rank_at_map_l Z hw m₁ m₂ tr₁ tr₂ map xz ha ra
    exact_pack ⟨i,j,a,b,l,a',vp,wp,lt,hg,aa,It_rank_at_d.member_l Z hw m₂ tr₂ theory₂ r' rb yz⟩

/-- 全部坏枝的序数图由一个实际函数同时给出，图中所有序数共用一个地面上界。 -/
noncomputable def It_ordinal_table_d (ω T Q G : M.Domain) : Prop :=
  ∃ B C F θ, (∀ b, M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b) ∧
    M.IsSetFunctionFromTo I F B C ∧ M.IsOrdinal θ ∧
    ∀ b g, Rd_entry_d b g F → It_ordinal_trace_d ω b Q G g ∧
      ∀ n u i a, Rd_entry_d n u g → KPair_d M u i a → M.mem a θ

theorem It_bad_table_d.ordinal_l (CM : M.Models ZFC) {ω T Q G : M.Domain}
    (hw : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω T Q G)
    (model : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R ∧
      M.TransitiveSet X ∧ Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R ∧
        ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a)
    (table : It_bad_table_d (ZFC.models_zf_l CM) ω T Q G) :
    It_ordinal_table_d (ZFC.models_zf_l CM) ω T Q G := by
  let Z := ZFC.models_zf_l CM
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨B,_,F,_,bad,ff,_,_,_,_,witness⟩ := table
  let ρ : Env M 3 := ⟨fun i => [G,Q,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ it_ordinal_trace_m (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest}
  have sat b g : φ.denote ρ b g ↔ It_ordinal_trace_d ω b Q G g :=
    readₛ it_ordinal_trace_sat_l Z ((ρ.push b).push g) ..
  have total b (hb : M.mem b B) : ∃ g, φ.denote ρ b g := by
    obtain_dep ⟨u,_,bu⟩ := ff.2.2 b hb
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,ladder,climb,_⟩ := witness b u bu
    exact (ladder.ordinal_l Z hw diagram model climb).imp fun g hg => (sat b g).mpr hg
  obtain_dep ⟨C,F',ff',read⟩ := ZFC.collect_choice_l J CM φ ρ B total
  obtain_dep ⟨θ,V,rV,cV⟩ := ZF.v_cover_l J Z C
  have tr := v_transitive_l J rV
  refine_pack ⟨B,C,F',θ,bad,ff',v_ordinal_l J rV,fun b g bg => ?_⟩
  have trace := (sat b g).mp (read b g bg)
  refine ⟨trace,fun n u i a nu p => ?_⟩
  have gV := tr C cV g (ff'.output_mem_of_pairMember bg)
  have aV := (p.mem_l M tr (rd_entry_transitive_l tr gV nu).2).2
  obtain_dep ⟨j,β,_,_,_,_,p',ord,_⟩ := trace.2.1 n u nu
  exact ZF.v_ordinal_height_l Z rV ((kpair_injective_l M p' p).2 ▸ ord) aV

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_BranchOrdinalRank
