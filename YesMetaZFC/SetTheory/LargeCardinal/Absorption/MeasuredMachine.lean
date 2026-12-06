import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredQueue
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Links
import YesMetaZFC.Model.SetTheory.ClassChoice

/-! # 带高层返回的实际吸收记录 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 高层记录为模型码、载体、关系、返回图及测度的两个参数。 -/
set_predicate Ab_high_d / ab_high_m (ω cU U V κ μ X η s) in M using Z,I,Z.1 :=
  ⟪∃ a : 6, rt_tuple_sat_l(a,s) ∧ Smem_d(a[0] ,a[1] ,a[2]) ∧
    Formula.satisfies_isTransitive_iff(a[1]) ∧ smap_sat_l(ω,a[0] ,cU,a[1] ,U,a[3]) ∧
    esp_entry(a[4] ,κ,a[3]) ∧ esp_entry(a[5] ,μ,a[3]) ∧
    esp_entry(X,V,a[3]) ∧ Formula.satisfies_isRestriction_iff(η,a[3] ,X)⟫

set_predicate Ab_measured_record_d / ab_measured_record_m (ω cV V W cU U κ μ i x p) in M using Z,I,Z.1 :=
  ⟪∃ r s, eb_pair(p,r,s) ∧ (∃ v : 26, Ab_record_row_d(v,ω,cV,V,W,i,x,r) ∧
    Ab_high_d(ω,cU,U,V,κ,μ,v[1] ,v[3] ,s))⟫

set_predicate Ab_measured_step_d / ab_measured_step_m (ω p q x) in M using Z,I,Z.1 :=
  ⟪∃ r s r' s' j K f, eb_pair(p,r,s) ∧ eb_pair(q,r',s') ∧
    (∃ v : 26, ∃ w : 26, ∃ a : 6, ∃ b : 6,
      rt_tuple_sat_l(v,r) ∧ rt_tuple_sat_l(w,r') ∧ ab_machine_step_sat_l(ω,v,w,j,K,x) ∧
      rt_tuple_sat_l(a,s) ∧ rt_tuple_sat_l(b,s') ∧ smap_sat_l(ω,a[0] ,b[0] ,a[1] ,b[1] ,f) ∧
      It_comp_d(f,b[3] ,a[3]) ∧ Formula.satisfies_isRestriction_iff(j,f,v[1]))⟫

variable (hZFC : M.Models ZFC)
local notation "Z₀" => ZFC.models_zf_l hZFC
local notation "J" => kp_pair_l (ZF.modelsKP Z₀)

/-- 固定秩目标包含临界点的全部子集，故它内部读到实际正规测度。 -/
theorem nm_target_measure_l {U c S α κ μ : M.Domain} (mt : Smem_d J c U S) (rank : V_d J α U)
    (κU : M.mem κ U) (μU : M.mem μ U) (measure : Nm_measure_d κ μ) :
    Nm_measure_d (M := smdl_structure_l J (R := S) mt.1.2.1) ⟨κ,κU⟩ ⟨μ,μU⟩ := by
  have ut := v_transitive_l J rank
  let nU : Nonempty {z // M.mem z U} := ⟨⟨κ,κU⟩⟩
  let ρ : Env (rt_model_l U nU) 2 := ⟨Fin.cases ⟨μ,μU⟩ (fun _ => ⟨κ,κU⟩),fun _ => ⟨κ,κU⟩⟩
  have hm := nm_measure_transitive_l Z₀.1 ut κU μU (fun x h => v_subset_mem_l J rank κU h) measure
  have hμ := (nm_measure_sat_l (rt_model_ext_l Z₀.1 ut nU) ρ (.bound 1) .newest).mpr hm
  have ex := (rf_ext_mem_l J Z₀.1 ut mt).native_l J mt.1.2.1
  exact (nm_measure_sat_l ex ⟨ρ.bound,ρ.free⟩ (.bound 1) .newest).mp
    ((smem_formula_l J mt nU (nm_measure_m (.bound 1) .newest) ρ).mp hμ)

/-- 读出原机器恰好选中的一轮后继，并在同一记录中加入高层返回与根嵌入。 -/
theorem Ab_measured_record_d.step_l
    {ω cV V W κ cU U S α μ i j a x p : M.Domain}
    (old : Ab_measured_record_d Z₀ ω cV V W cU U κ μ i a p) (hw : M.IsOmega ω)
    (mv : Smem_d J cV V W) (rankV : V_d J κ V) (regκ : M.IsRegularCardinal J κ)
    (mt : Smem_d J cU U S) (rankU : V_d J α U) (regU : M.IsRegularCardinal J α)
    (measure : Nm_measure_d κ μ)
    (succ : M.SuccessorOf j i) (fx : Fn0_d ω ω x) :
    ∃ q, Ab_measured_record_d Z₀ ω cV V W cU U κ μ j x q ∧ Ab_measured_step_d Z₀ ω p q x := by
  obtain ⟨r,s,ps,v,⟨vr,frame,vi,_⟩,A,as,mp,pt,top,kk,uu,xV,cut⟩ := old
  let kp := ZF.modelsKP Z₀
  have ut := v_transitive_l J rankU
  have κU := top.1.1.output_mem_of_pairMember kk
  have μU := top.1.1.output_mem_of_pairMember uu
  let k : (smdl_structure_l J (R := A 2) mp.1.2.1).Domain := ⟨A 4,top.1.1.input_mem_of_pairMember kk⟩
  let u : (smdl_structure_l J (R := A 2) mp.1.2.1).Domain := ⟨A 5,top.1.1.input_mem_of_pairMember uu⟩
  let κ' : (smdl_structure_l J (R := S) mt.1.2.1).Domain := ⟨κ,κU⟩
  let μ' : (smdl_structure_l J (R := S) mt.1.2.1).Domain := ⟨μ,μU⟩
  have actual := nm_target_measure_l hZFC mt rankU κU μU measure
  have meas : Nm_measure_d k u :=
    (nm_measure_map_l Z₀ hw pt ut mp mt top (k := k) (u := u) (k' := κ') (u' := μ') kk uu).mpr actual
  obtain ⟨D,F,hu,hf,rs,_⟩ := vr_source_l Z₀ rankU regU.isLimitOrdinal
    (ZF.v_ordinal_height_l Z₀ rankU regκ.isCardinal.1 κU) rankV
  have rank : Vr_d (A 1) k.val (v 1) :=
    (top.hierarchy_l Z₀ hw pt ut mp mt kk xV).mpr ⟨D,F,hu,hf,fun z _ => rs z⟩
  obtain ⟨r',w,e,K,wr,next,step,round⟩ := frame.step_l hZFC hw rankV mv fx
  have stage : M.SuccessorOf (v 7) i := vi ▸ frame.queue.stage
  have nextIndex : w 14 = j := step.2.1.trans (stage.eq Z₀.1 succ)
  obtain ⟨o,T,Q,G,E,B,P,ho,tree,copy,branch,cone,leg⟩ := round
  obtain ⟨c,Y,R,τ,my,yt,_,back,ηcut,yV,f,ef,tr,cut',k₁,u₁,kr,ur,_,_⟩ :=
    nm_measured_round_l hZFC tree copy frame.queue.frame.theory frame.queue.frame.model
      frame.queue.frame.transitive ho branch cone next.queue.frame.model next.queue.frame.transitive
      mv rankV next.queue.frame.returns leg step.1.square mt rankU regU regκ mp pt top k u meas kk uu xV rank cut
  let b : Fin 6 → M.Domain := fun i => [c,Y,R,τ,k₁.val,u₁.val].get i
  obtain ⟨s',bs⟩ := rt_tuple_exists_l kp b
  obtain ⟨q,qr⟩ := (J).total r' s'
  exact ⟨q,⟨r',s',qr,w,⟨wr,next,nextIndex,step.1.real⟩,b,bs,my,yt,back,kr,ur,yV,ηcut⟩,
    r,s,r',s',e,K,f,ps,qr,v,w,A,b,vr,wr,step,as,bs,ef,tr,cut'⟩

/-- 用原队列指定的实数列推进内部 ω 轮，同时保留旧低层记录和每条高层过渡。 -/
theorem ab_measured_run_l {ω cV V W κ cU U S α μ o p E X : M.Domain}
    (hw : M.IsOmega ω) (ho : ∀ y, ¬ M.mem y o)
    (mv : Smem_d I cV V W) (rankV : V_d I κ V) (regκ : M.IsRegularCardinal I κ)
    (mt : Smem_d I cU U S) (rankU : V_d I α U) (regU : M.IsRegularCardinal I α)
    (measure : Nm_measure_d κ μ)
    (enum : M.IsSetFunctionFromTo J E ω X) (reals : ∀ x, M.mem x X → Fn0_d ω ω x)
    (root : ∃ x, Rd_entry_d o x E ∧ Ab_measured_record_d Z₀ ω cV V W cU U κ μ o x p) :
    ∃ D F, M.IsSetFunctionFromTo J F ω D ∧ Rd_entry_d o p F ∧
      (∀ i r, Rd_entry_d i r F → ∃ x, Rd_entry_d i x E ∧
        Ab_measured_record_d Z₀ ω cV V W cU U κ μ i x r) ∧
      ∀ i j r s x, M.SuccessorOf j i → Rd_entry_d i r F → Rd_entry_d j s F → Rd_entry_d j x E →
        Ab_measured_step_d Z₀ ω r s x := by
  let ρ : Env M 9 := ⟨fun i => [ω,cV,V,W,cU,U,κ,μ,E].get i,fun _ => ω⟩
  let φ : BinarySchema 9 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 11))
      (ab_measured_record_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 9) (.bound 10) (.bound 2) .newest (.bound 1))) }
  let ψ : UnarySchema 11 := {
    code := closedₛ .existsE (.existsE (.conj (KP.succ0_m (.bound 1) (.bound 4))
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 13))
        (ab_measured_step_m (.bound 5) (.bound 3) (.bound 2) .newest)))) }
  have row i r : φ.denote ρ i r ↔ ∃ x, Rd_entry_d i x E ∧
      Ab_measured_record_d Z₀ ω cV V W cU U κ μ i x r := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z₀.1,ab_measured_record_sat_l Z₀]
    rfl
  have move i r s : ψ.denote ((ρ.push i).push r) s ↔ ∃ j x, M.SuccessorOf j i ∧
      Rd_entry_d j x E ∧ Ab_measured_step_d Z₀ ω r s x := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      KP.succ0_sat_l Z₀.1,rd_entry0_sat_l Z₀.1,ab_measured_step_sat_l Z₀]
    rfl
  obtain ⟨D,F,fn,first,rows,steps⟩ := ZFC.class_indexed_choice_l J hZFC φ ψ ρ hw ho ((row o p).mpr root) (by
    intro i j r hi ij old
    obtain ⟨j',sc,hj⟩ := hw.1.2 i hi
    have eq := sc.eq Z₀.1 ij
    subst j'
    obtain ⟨x,hx,jx⟩ := enum.2.2 j hj
    obtain ⟨a,_,before⟩ := (row i r).mp old
    obtain ⟨s,next,step⟩ := before.step_l hZFC hw mv rankV regκ mt rankU regU measure ij (reals x hx)
    exact ⟨s,(row j s).mpr ⟨x,jx,next⟩,(move i r s).mpr ⟨j,x,ij,jx,step⟩⟩)
  refine ⟨D,F,fn,first,fun i r ir => (row i r).mp (rows i r ir),?_⟩
  intro i j r s x ij ir js jx
  obtain ⟨j',x',ij',jx',step⟩ := (move i r s).mp (steps i j r s ij ir js)
  have eq := ij'.eq Z₀.1 ij
  subst j'
  exact enum.1.2 j x' x jx' jx ▸ step

end YesMetaZFC.SetTheory.LargeCardinal
