import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerRank
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.Model.SetTheory.ReducedPower.FullEmbedding
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 正规测度的内部秩尾后继 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 整个函数族的正规超幂在背景内部坍塌。旧低秩层逐点固定，
恒等代表坍塌为原临界点，常值临界点则严格增长。 -/
theorem nm_rank_step_l {ω κ U V c X R : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (rank : V_d I κ V) (source : Smem_d I c X R) (trans : M.TransitiveSet X) (inκ : M.mem κ X) :
    ∃ b G p C T i F d Y S j K, M.IsFunctionSpace I G κ X ∧ Rp_model_d I κ X U R b G p C T ∧
      Smem_d I d Y S ∧ M.TransitiveSet Y ∧ Wc_graph_d C T F ∧ M.IsSetBijectionFromTo I F C Y ∧
      Smap_d I ω c b X C i ∧ Smap_d I ω b d C Y F ∧ Smap_d I ω c d X Y j ∧
      (∀ x B, Rd_entry_d x B i ↔ M.mem x X ∧ ∃ f, M.mem f G ∧ Rs_const_d κ x f ∧ Rd_entry_d f B p) ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ B, Rd_entry_d x B i ∧ Rd_entry_d B y F) ∧
      Rd_entry_d κ K j ∧ M.mem κ K ∧
      ∀ x, M.mem x X → M.mem x V → Rd_entry_d x x j := by
  obtain_dep ⟨G,space⟩ := ZF.exists_functionSpace Z I κ X
  have funs f (hf : M.mem f G) := fn0_of_function_l (ZF.modelsKP Z) ((space f).mp hf)
  have constant x (hx : M.mem x X) : ∃ f, M.mem f G ∧ Rs_const_d κ x f := by
    obtain_dep ⟨f,hf,spec⟩ := ZF.exists_constantFunction Z I (source := κ) hx
    exact ⟨f,(space f).mpr hf,fun i hi => (spec i x).mpr ⟨hi,rfl⟩⟩
  obtain_dep ⟨b,p,C,T,model⟩ := rp_model_exists_l I Z hU.1.base_l funs
    ((constant κ inκ).imp fun _ h => h.1) R
  obtain_dep ⟨i,ei,ci⟩ := rp_full_diagonal_l hZFC hw hU source.1 model space
  have fi := ei.1.1
  obtain_dep ⟨R₀,wf,memR⟩ := wf_membership_l Z X
  have wfX : Wf_rel_d X R := fun A sub hA => (wf A sub hA).imp fun a h =>
    ⟨h.1,fun z hz zr => h.2 z hz ((memR z a).mpr ((source.2 z a).mp zr))⟩
  have extX : Wc_ext_d X R := fun x hx y hy same => Z.1.eq_of_same_members x y (fun z =>
    ⟨fun h => ((source.2 z y).mp ((same z (trans x hx z h)).mp
      ((source.2 z x).mpr ⟨trans x hx z h,hx,h⟩))).2.2,
     fun h => ((source.2 z x).mp ((same z (trans y hy z h)).mpr
      ((source.2 z y).mpr ⟨trans y hy z h,hy,h⟩))).2.2⟩)
  have wfC := rp_wf_l Z hw (ZFC.dc_l I hZFC hw) hU.1
    (ed_countable_l wκ hU.2.1 complete) (fun _ h => h) wfX model
  obtain_dep ⟨Y,F,_,d,S,ty,collapse,bj,target,ef,_,_,_⟩ :=
    wc_smaps_l Z hw model.code wfC (ei.extensional_l Z hw source.1 model.code extX)
  obtain_dep ⟨j,ej,cj⟩ := smap_comp_l I Z ei ef
  -- 原约化幂的类与逐点定义的正规超幂使用同一代表图。
  let rep (f : M.Domain) (h : M.mem f G) : Nu_rep_m I κ :=
    ⟨f,(fn0_function_l (ZF.modelsKP Z) (funs f h)).1,(fn0_function_l (ZF.modelsKP Z) (funs f h)).2.1⟩
  have rel {f g B E} (hf : Rd_entry_d f B p) (hg : Rd_entry_d g E p) :
      Rd_entry_d B E T ↔ nu_member_d I hU.1
        (nu_class_l I hU.1 (rep f (model.map.projection.input_mem_of_pairMember hf)))
        (nu_class_l I hU.1 (rep g (model.map.projection.input_mem_of_pairMember hg))) := by
    rw [nu_class_member_l]
    refine (model.relation f g B E hf hg).trans ⟨?_,?_⟩
    · rintro ⟨A,hA,h⟩
      exact ⟨A,hA,fun v hv => by
        obtain_dep ⟨x,_,y,_,fx,gy,m⟩ := h v hv
        exact ⟨x,y,fx,gy,((source.2 x y).mp m).2.2⟩⟩
    · rintro ⟨A,hA,h⟩
      exact ⟨A,hA,fun v hv => by
        obtain_dep ⟨x,y,fx,gy,m⟩ := h v hv
        have hx := (funs f (model.map.projection.input_mem_of_pairMember hf) |>.bound_l fx).2
        have hy := (funs g (model.map.projection.input_mem_of_pairMember hg) |>.bound_l gy).2
        exact ⟨x,hx,y,hy,fx,gy,(source.2 x y).mpr ⟨hx,hy,m⟩⟩⟩
  have cls {f B x} (hf : Rd_entry_d f B p) (hx : M.mem x X) :
      Nu_image_d I hU.1 x (nu_class_l I hU.1 (rep f (model.map.projection.input_mem_of_pairMember hf))) ↔
        Rd_entry_d x B i := by
    constructor
    · rintro ⟨g,gx,eq⟩
      obtain_dep ⟨t,ht,tx⟩ := constant x hx
      obtain_dep ⟨E,_,tE⟩ := model.map.projection.2.2 t ht
      have tt : Nu_const_d I x (rep t ht) := tx
      have eqt : Nu_eq_d I U (rep t ht) g := ⟨κ,hU.1.2.1,fun v hv => ⟨x,x,tt v hv,gx v hv,rfl⟩⟩
      have same := Nu_eq_d.trans_l I hU.1 eqt ((nu_class_eq_l I hU.1 _ _).mp eq)
      have EB := (rp_kernel_l I Z.1 hU.1.base_l model.map tE hf).mpr (by
        obtain_dep ⟨A,hA,read⟩ := same
        exact ⟨A,hA,fun v hv => by
          obtain_dep ⟨a,b,va,vb,rfl⟩ := read v hv
          exact ⟨a,(funs t ht |>.bound_l va).2,va,vb⟩⟩)
      exact (ci x B).mpr ⟨hx,t,ht,tx,EB ▸ tE⟩
    · intro h
      obtain_dep ⟨_,t,ht,tx,tB⟩ := (ci x B).mp h
      refine ⟨rep t ht,tx,(nu_class_eq_l I hU.1 _ _).mpr ?_⟩
      obtain_dep ⟨A,hA,read⟩ := (rp_kernel_l I Z.1 hU.1.base_l model.map tB hf).mp rfl
      exact ⟨A,hA,fun v hv => by
        obtain_dep ⟨a,_,va,vb⟩ := read v hv
        exact ⟨a,a,va,vb,rfl⟩⟩
  have low x (hx : M.mem x X) (hxV : M.mem x V) {E} (xE : Rd_entry_d x E i) (B : M.Domain)
      (hB : M.mem B C) : Rd_entry_d B E T ↔ ∃ y, M.mem y x ∧ Rd_entry_d y B i := by
    obtain_dep ⟨f,fB⟩ := (model.map.range B).mp hB
    obtain_dep ⟨_,g,_,_,gE⟩ := (ci x E).mp xE
    refine (rel fB gE).trans ((nu_rank_pred_l Z hZFC hw wκ hκ hU hn complete rank hxV
      ((cls gE hx).mpr xE) _).trans ?_)
    exact exists_congr fun y => and_congr_right fun hy => cls fB (trans x hx y hy)
  let ψ : UnarySchema 3 := {
    code := closedₛ (.imp (.mem .newest (.bound 1))
      (.imp (.mem .newest (.bound 2)) (rd_entry0_m .newest .newest (.bound 3)))) }
  let η : Env M 3 := ⟨Fin.cases X (Fin.cases V (fun _ => j)),fun _ => j⟩
  have sat x : ψ.denote η x ↔ M.mem x X → M.mem x V → Rd_entry_d x x j := by
    simp only [ψ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  have fixed x : M.mem x X → M.mem x V → Rd_entry_d x x j := by
    apply (sat x).mp
    refine ZF.mem_ind_l M Z I ψ η ?_ x
    intro t ih
    apply (sat t).mpr
    intro ht htV
    obtain_dep ⟨E,hE,tE⟩ := fi.2.2 t ht
    obtain_dep ⟨u,_,Eu⟩ := bj.1.1.2.2 E hE
    have eq : u = t := Z.1.eq_of_same_members _ _ (fun v => by
      refine ((collapse.2 E u Eu).2.2 v).trans ⟨?_,?_⟩
      · rintro ⟨B,hB,BE,Bv⟩
        obtain_dep ⟨a,ha,aB⟩ := (low t ht htV tE B hB).mp BE
        have hx := trans t ht a ha
        have aa := (sat a).mp (ih a ha) hx (v_transitive_l I rank t htV a ha)
        have va := ej.1.1.1.2 _ _ _ ((cj a v).mpr ⟨hx,B,aB,Bv⟩) aa
        exact va.symm ▸ ha
      · intro vt
        have hv := trans t ht v vt
        have vv := (sat v).mp (ih v vt) hv (v_transitive_l I rank t htV v vt)
        obtain_dep ⟨_,B,vB,Bv⟩ := (cj v v).mp vv
        have hB := fi.output_mem_of_pairMember vB
        exact ⟨B,hB,(low t ht htV tE B hB).mpr ⟨v,vt,vB⟩,Bv⟩)
    exact (cj t t).mpr ⟨ht,E,tE,eq ▸ Eu⟩
  obtain_dep ⟨s,hs⟩ := nu_identity_exists_l Z κ
  have sf : M.IsSetFunctionFromTo I s.graph κ X := ⟨s.function,s.domain,fun v hv =>
    ⟨v,trans κ inκ v hv,hs v hv⟩⟩
  have sG := (space s.graph).mpr sf
  obtain_dep ⟨B,hB,sB⟩ := model.map.projection.2.2 s.graph sG
  obtain_dep ⟨v,_,Bv⟩ := bj.1.1.2.2 B hB
  have eqs : rep s.graph (model.map.projection.input_mem_of_pairMember sB) = s := by cases s; rfl
  have eqv : v = κ := Z.1.eq_of_same_members _ _ (fun t => by
    refine ((collapse.2 B v Bv).2.2 t).trans ⟨?_,?_⟩
    · rintro ⟨E,hE,EB,Et⟩
      obtain_dep ⟨f,fE⟩ := (model.map.range E).mp hE
      have edge := (rel fE sB).mp EB
      rw [eqs] at edge
      obtain_dep ⟨a,ha,img⟩ := (nu_identity_seed_l Z hκ hU hn complete normal hs _).mp edge
      have hX := trans κ inκ a ha
      have aj := (cj a t).mpr ⟨hX,E,(cls fE hX).mp img,Et⟩
      have ta := ej.1.1.1.2 _ _ _ aj (fixed a hX (ZF.v_ordinal_mem_l I Z rank ha))
      exact ta.symm ▸ ha
    · intro ht
      have hX := trans κ inκ t ht
      obtain_dep ⟨_,E,tE,Et⟩ := (cj t t).mp (fixed t hX (ZF.v_ordinal_mem_l I Z rank ht))
      obtain_dep ⟨_,f,_,_,fE⟩ := (ci t E).mp tE
      refine ⟨E,fi.output_mem_of_pairMember tE,(rel fE sB).mpr ?_,Et⟩
      rw [eqs]
      exact (nu_identity_seed_l Z hκ hU hn complete normal hs _).mpr ⟨t,ht,(cls fE hX).mpr tE⟩)
  obtain_dep ⟨E,hE,κE⟩ := fi.2.2 κ inκ
  obtain_dep ⟨K,_,EK⟩ := bj.1.1.2.2 E hE
  obtain_dep ⟨_,g,_,gκ,gE⟩ := (ci κ E).mp κE
  have BE : Rd_entry_d B E T := by
    apply (rel sB gE).mpr
    rw [nu_class_member_l]
    exact ⟨κ,hU.1.2.1,fun a ha => ⟨a,κ,hs a ha,gκ a ha,ha⟩⟩
  have κK := ((collapse.2 E K EK).2.2 κ).mpr ⟨B,hB,BE,eqv ▸ Bv⟩
  exact_pack ⟨b,G,p,C,T,i,F,d,Y,S,j,K,space,model,target,ty,collapse,bj,ei,ef,ej,ci,cj,
    (cj κ K).mpr ⟨inκ,E,κE,EK⟩,κK,fixed⟩

end YesMetaZFC.SetTheory.LargeCardinal
