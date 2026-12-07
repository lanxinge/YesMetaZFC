import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveCount
import YesMetaZFC.SetTheory.Pmax.Closure.StrengthDominance
import YesMetaZFC.SetTheory.Pmax.Closure.ChainCritical

/-! # 在实际极限行表上构造各行的规范函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在较晚极限行中重做逐阶段计数，并从同一份内部历史得到满射和支配俱乐部。 -/
theorem Cl_limit_row_table_d.cuts_l {ω Ω z δ a E F N J X : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) : Cl_chain_cuts_d Z δ N := by
  intro i Y iy
  have iw := (h.models.2 i).mpr ⟨Y,iy⟩
  obtain_dep ⟨j,s,jω⟩ := hw.1.2 i iw
  obtain_dep ⟨W,jw⟩ := (h.models.2 j).mp jω
  obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
  obtain_dep ⟨U,ju⟩ := (h.ideals.2 j).mp jω
  obtain_dep ⟨yW,_,_,p,r,v,ip,hc,ar,vr,cv,vy,vl⟩ := h.link s.predecessor_mem iy il jw ju
  obtain_dep ⟨p',P,r',v',ip',_,_,_,_,_⟩ := h.row i Y L iy il
  obtain_dep ⟨q,Q,t,w,_,_,_,cw,ww,_⟩ := h.row j W U jw ju
  have ep := ef.2 i p' p ip' ip
  subst p'
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨_,qroot⟩ := Q.row_l Z wf hw
  obtain_dep ⟨hist,ha,tip,tr,src,zv,kv,_,_,eval⟩ := cl_limit_record_read_l Z hw P root cv
  obtain_dep ⟨next,_,last,tw,sw,zw,kw,_,_,_⟩ := cl_limit_record_read_l Z hw Q qroot cw
  obtain_dep ⟨_,_,_,work,sep',ωW',nw',height'⟩ := h.theory j W U jw ju
  subst Y W
  have m := next.diagram.elementary z δ (w 14) Q.c Q.D Q.R (w 11) (w 12) (w 13) zw next.first last Q.src.1 sw.1
  let K' := m.native_models_l Z hw Q.src.1 sw.1 Q.kpD
  let D := smdl_structure_l I (R := w 13) sw.1.2.1
  have sep : Sep_schema_d D := Co_zf_core_d.separates_l (m.native_models_l Z hw Q.src.1 sw.1 Q.circle.core)
  have choice : ∀ A, ∃ ν f, D.IsOrdinal ν ∧ D.IsSetBijectionFromTo (kp_pair_l K') f ν A :=
    co_ordinal_choice_image_l Z hw Q.src.1 sw.1 m Q.kpD K' Q.circle.choice
  obtain_dep ⟨ωW,nw,height⟩ := cl_condition_native_height_l Z hw Q tw sw m kw K'
  have δW := m.1.1.output_mem_of_pairMember kw
  have owned i : M.mem (v i) (w 12) := Rt_tuple_d.members_l vr tw ar i
  obtain_dep ⟨counts,_⟩ := cl_archive_early_count_l Z wf hw zero P cv work owned hc work.kappa_mem ωW' sep' nw' height'
  have owns k c A R f (kc : Rd_entry_d k c (v 3)) (_ : M.TransitiveSet A) (sm : Smem_d I c A R)
      (kf : It_map_d (v 4) k δ f) : M.mem A (w 12) ∧ M.mem f (w 12) := by
    obtain_dep ⟨B,bB,T,_,mc,_⟩ := eval.2.1 k ((hist.diagram.model_domain k).mpr ⟨c,kc⟩) c
      (eval.1.2.1.bound_l kc).2 kc
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm.1 ((co_member0_iff_l K).mp mc).2.1
    obtain_dep ⟨p,_,pf⟩ := kf
    exact ⟨tw (v 0) (owned 0) A bB,tw (v 0) (owned 0) f (eval.1.2.2.1.bound_l pf).2⟩
  obtain_dep ⟨β,π,f,ordβ,cut,club⟩ := cl_history_canonical_cut_l Z wf hw zero P root hist ha tip tr src zv kv
    sw tw K' δW ωW yW (owned 14) (owned 4) owns counts sep choice nw height
  exact_pack ⟨j,w 12,β,π,f,jw,ordβ,cut,club⟩

/-- 对任意许可的共同正规超滤子，识别共同商的完整临界初段并给出可数序型。 -/
theorem Cl_limit_row_table_d.initial_l {ω Ω z δ a E F N J X U : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (sub : M.MemberSubset U X) (ultra : Sf_ultra_d X δ U) (norm : Cl_normal_d X δ U)
    (avoid : ∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U) :
    ∃ W R G c P C T k b B Θ e,
      (∀ θ, M.mem θ W ↔ ∃ j D, Rd_entry_d j D N ∧ ∀ x, M.mem x θ ↔ M.mem x D ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Rd_entry_d k b P ∧
      (∀ n y, Rd_entry_d n y k ↔ M.mem n δ ∧ y = δ) ∧
      (∀ x, M.mem x B ↔ M.mem x C ∧ Rd_entry_d x b T) ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d B T Θ e ∧ M.CardinalLessOrEqual I Θ ω := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨W,R,G,c,P,C,T,k,b,B,Θ,e,heights,rel,pool,model,kb,read,cut,un,ord,iso⟩ :=
    cl_critical_initial_chain_l Z (hw.isOrdinal K) ⟨i,iw⟩ h.models.1 h.models.2 h.union
      (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) (by
        intro j D jd
        obtain_dep ⟨V,jv⟩ := (h.ideals.2 j).mp ((h.models.2 j).mpr ⟨D,jd⟩)
        obtain_dep ⟨c,R,B,src,sep,_⟩ := h.theory j D V jd jv
        let L := smdl_structure_l I (R := R) src.model.1.2.1
        let k : L.Domain := ⟨δ,src.kappa_mem⟩
        let v : L.Domain := ⟨V,src.ideal_mem⟩
        let ρ : Env L 1 := ⟨fun _ => k,fun _ => k⟩
        let η := image_env_l (Subtype.val : L.Domain → M.Domain) ρ
        have lim := (KP.limit0_sat_l src.kp ρ .newest).mp
          ((smem_delta_image_l I src.model src.transitive (KP.limit0_delta_l _) ρ).mpr
            ((KP.limit0_sat_l K η .newest).mpr src.limit))
        have bound : Id_bounded_d k v := fun x hx => (smem_member_l I src.model.1 src.model.2 x v).mpr
          (src.bounded x.val ((smem_member_l I src.model.1 src.model.2 x k).mp hx))
        exact_pack ⟨c,R,src.transitive,src.model,src.kp,sep,k,v,rfl,lim,src.ideal.1,bound,src.normal,fun A => avoid j V A jv⟩)
      (Cl_limit_row_table_d.cuts_l CM wf hw zero ef h) ultra sub norm
  have support : M.MemberSubset Θ X := by
    intro x hx
    obtain_dep ⟨θ,hθ,xt⟩ := (un x).mp hx
    obtain_dep ⟨j,D,jd,r⟩ := (heights θ).mp hθ
    exact (h.union x).mpr ⟨j,(h.models.2 j).mpr ⟨D,jd⟩,D,jd,((r x).mp xt).1⟩
  obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I support
  obtain_dep ⟨g,hg⟩ := h.count
  exact_pack ⟨W,R,G,c,P,C,T,k,b,B,Θ,e,heights,rel,pool,model,kb,read,cut,un,ord,iso,
    ZF.exists_compositionInjection Z I hf hg⟩

/-- 使指定正集进入共同正规超滤子，再形成同一个具有真实临界初段的原共同商。 -/
theorem Cl_limit_row_table_d.critical_l {ω Ω z δ a E F N J X i Y L p : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) (py : M.mem p Y) (pos : Id_pos_d δ L p) :
    ∃ U W R G c P C T k b B Θ e,
      M.mem p U ∧ M.MemberSubset U X ∧ Sf_ultra_d X δ U ∧ Cl_normal_d X δ U ∧
      (∀ j V A, Rd_entry_d j V J → M.mem A V → ¬ M.mem A U) ∧
      (∀ θ, M.mem θ W ↔ ∃ j D, Rd_entry_d j D N ∧ ∀ x, M.mem x θ ↔ M.mem x D ∧ M.IsOrdinal x) ∧
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) ∧
      Rp_model_d I δ X U R c G P C T ∧ Rd_entry_d k b P ∧
      (∀ n y, Rd_entry_d n y k ↔ M.mem n δ ∧ y = δ) ∧
      (∀ x, M.mem x B ↔ M.mem x C ∧ Rd_entry_d x b T) ∧
      M.IsUnionOf Θ W ∧ M.IsOrdinal Θ ∧ Wc_iso_d B T Θ e ∧ M.CardinalLessOrEqual I Θ ω := by
  obtain_dep ⟨_,U,_,pu,sub,ultra,norm,avoid⟩ := Cl_limit_row_table_d.seed_l CM hw h iy il py pos
  obtain_dep ⟨W,R,G,c,P,C,T,k,b,B,Θ,e,rest⟩ := Cl_limit_row_table_d.initial_l CM wf hw zero ef h sub ultra norm avoid
  exact_pack ⟨U,W,R,G,c,P,C,T,k,b,B,Θ,e,pu,sub,ultra,norm,avoid,rest⟩

end YesMetaZFC.SetTheory.Pmax
