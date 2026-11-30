import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePullback
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateWitness
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.Pmax.Iteration.LocalTheory

/-! # 固定其余参数后，从子模板的实际拉回树回收绑定值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

private set_predicate Kq_left_entry_d / kq_left_entry_m (ω P Q q e) in M :=
  ⟪∃ i ∈ ω, ∃ a ∈ ω, kpair0_sat_l(e,i,a) ∧ ∃ p ∈ Q, ∃ b ∈ P,
    rd_entry0_sat_l(i,p,q) ∧ kpair0_sat_l(p,a,b)⟫

/-- 绑定值是实际分支的首坐标图，由工作模型在 ω×ω 内直接分离。 -/
private theorem kq_left_real_l {X c R ω P Q L q : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (wX : M.mem ω X) (pX : M.mem P X) (qX : M.mem Q X) (lX : M.mem L X) (bX : M.mem q X)
    (fq : M.IsSetFunctionFromTo I q ω Q)
    (pair : M.IsCartesianProduct I Q ω P) (prod : M.IsCartesianProduct I L ω ω) :
    ∃ x, M.mem x X ∧ M.IsLeftFunctionProjection I x q ω ω := by
  obtain ⟨j,left⟩ := tp_left_l I Z pair
  obtain ⟨x,fx,rows⟩ := ZF.fseq_compose_l I Z left.1 fq
  have proj := (left.projection_l I Z fq).mp rows
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 4 := ⟨fun i => [⟨ω,wX⟩,⟨P,pX⟩,⟨Q,qX⟩,⟨q,bX⟩].get i,fun _ => ⟨q,bX⟩⟩
  let φ : UnarySchema 4 := {code := closedₛ kq_left_entry_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest}
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))))))
  obtain ⟨y,yX,spec⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨L,lX⟩
  let η : Env M 4 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have read e : φ.denote η e ↔ Kq_left_entry_d ω P Q q e :=
    readₛ kq_left_entry_sat_l Z.1 (η.push e) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have eq : y = x := Z.1.eq_of_same_members _ _ fun e => by
    constructor
    · intro h
      obtain ⟨i,_,a,_,ia,p,_,b,_,ip,pab⟩ := (read e).mp ((spec e).mp h).2
      obtain ⟨e',ea,he⟩ := (proj.2 i a).mpr ⟨p,b,ip,pab⟩
      exact ((I).unique ea ia) ▸ he
    · intro h
      obtain ⟨i,a,ia⟩ := fx.1.1 e h
      have edge : Rd_entry_d i a x := ⟨e,ia,h⟩
      obtain ⟨p,b,ip,pab⟩ := (proj.2 i a).mp edge
      have iw := fx.input_mem_of_pairMember edge
      have aw := fx.output_mem_of_pairMember edge
      have pQ := fq.output_mem_of_pairMember ip
      obtain ⟨a',_,b',b'P,p'⟩ := (pair p).mp pQ
      have bP := (kpair_injective_l M p' pab).2 ▸ b'P
      exact (spec e).mpr ⟨(prod e).mpr ⟨i,iw,a,aw,ia⟩,
        (read e).mpr ⟨i,iw,a,aw,ia,p,pQ,b,bP,ip,pab⟩⟩
  exact ⟨x,eq ▸ yX,proj⟩

/-- 对实际子树，没有约束绑定值必须预先属于工作模型。整树回收提供其中真正的见证实数。 -/
theorem kq_cons_witness_native_l {X c R ω B C L J o a s P Q F T : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (power : ∀ A, ∃ P, (smdl_structure_l I (R := R) src.1.2.1).IsPowerSetOf P A) (alg : Sc_algebra_d X)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x o) (ow : M.mem o ω) (aw : M.mem a ω)
    (wX : M.mem ω X) (cX : M.mem C X) (lX : M.mem L X) (jX : M.mem J X) (sX : M.mem s X)
    (pX : M.mem P X) (qX : M.mem Q X) (tX : M.mem T X)
    (ba : Baire_d I ω B) (fs : Fn0_d a C s) (reals : ∀ r, M.mem r C → Fn0_d ω ω r)
    (prod : M.IsCartesianProduct I L ω ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (pair : M.IsCartesianProduct I Q ω P) (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (has : ∃ x t z, M.mem x B ∧ Cons_d I o x s t ∧ Rs_pack_d I ω t z ∧ Tp_projection_d I ω ω Q F T z) :
    ∃ x, M.mem x X ∧ M.mem x B ∧ ∃ b t z, M.SuccessorOf b a ∧ M.IsSetFunctionFromTo I t b B ∧
      Cons_d I o x s t ∧ Rs_pack_d I ω t z ∧ Tp_projection_d I ω ω Q F T z := by
  obtain ⟨K,kX,words⟩ := kq_fseq_native_l Z src tr sep power alg hw wX wX
  obtain ⟨g,gX,map,eval⟩ := kq_prefix_graph_l Z src tr sep alg hw hz ow aw wX cX lX jX sX kX ba fs reals table words
  obtain ⟨F',U,space',uX,trU,pull⟩ :=
    kq_pullback_native_l Z src tr sep power alg hw wX pX qX kX gX tX pair words map ⟨F,space,tree⟩
  have eq := Z.1.eq_of_same_members F' F fun q => (space' q).trans (space q).symm
  subst F'
  obtain ⟨x,t,z,xB,cons,pack,h⟩ := has
  have fx := fn0_of_function_l kp ((ba.2 x).mp xB)
  obtain ⟨q,fq,qU,_⟩ := (pull.projection_l Z map hw words space pair fx pack.1.1 (eval x t z xB cons pack)).mpr h
  obtain ⟨r,rX,fr,rU⟩ := mh_branch_rank_capture_l Z src tr hw rank wX qX uX space trU ⟨q,fq,qU⟩
  obtain ⟨y,yX,left⟩ := kq_left_real_l Z src tr sep wX pX qX lX rX fr pair prod
  have yB := (ba.2 y).mpr left.1
  have tail := (fn0_function_l kp fs).mono_target_l I (fun r hr => (ba.2 r).mpr (fn0_function_l kp (reals r hr)))
  obtain ⟨b,t,bw,ab,ft,cons⟩ := cons_exists_l I Z hw hz yB aw tail
  obtain ⟨u,_,pack,_⟩ := rs_pack_exists_l Z ba bw ft
  exact ⟨y,yX,yB,b,t,u,ab,ft,cons,pack,
    (pull.projection_l Z map hw words space pair (fn0_of_function_l kp left.1) pack.1.1
      (eval y t u yB cons pack)).mp ⟨r,fr,rU,left⟩⟩

/-- 准备档案给出的原生理论足以在同一模型内回收相邻量词模板的见证。 -/
theorem kq_witness_native_l {X c R ω B C L J A P Q F T W G S : M.Domain} {n : Nat}
    {φ : Rt_form_m (n + 1)}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wX : M.mem ω X) (cX : M.mem C X) (lX : M.mem L X) (jX : M.mem J X)
    (pX : M.mem P X) (qX : M.mem Q X) (tX : M.mem T X)
    (prod : M.IsCartesianProduct I L ω ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (pair : M.IsCartesianProduct I Q ω P) (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (ba : Baire_d I ω B) (reals : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x))
    (repr : Kq_template_d I ω A B W G S φ)
    (same : ∀ x, Tp_projection_d I ω ω Q F T x ↔ Tp_projection_d I ω ω W G S x)
    (v : Fin n → M.Domain) (vX : ∀ i, M.mem (v i) X) (vB : ∀ i, M.mem (v i) B)
    (yes : Rt_truth_d A B (.existsR φ) v) :
    ∃ y, M.mem y X ∧ M.mem y B ∧ Rt_truth_d A B φ (Fin.cases y v) := by
  obtain ⟨kpX,weak,_,_,th,_⟩ := il_source_theory_l Z wf hw src tr theory
  have alg := th.algebra_l I kp tr src
  obtain ⟨s,sX,seq⟩ := kq_sequence_mem_l Z src tr kpX v vX
  obtain ⟨o,hz,ow⟩ := hw.1.1
  have no : Num_d 0 o := hz
  obtain ⟨a,na⟩ := num_exists_l kp n
  have aw := num_mem_l Z.1 hw na
  have fs := fn0_of_function_l kp (seq.function_l I kp na (fun i =>
    (reals (v i) (vX i)).mpr (fn0_of_function_l kp ((ba.2 (v i)).mp (vB i)))))
  have real x (hx : M.mem x C) := (reals x (tr C cX x hx)).mp hx
  have fB := seq.function_l I kp na vB
  have cons_seq {b t y : M.Domain} (yB : M.mem y B) (ab : M.SuccessorOf b a)
      (ft : M.IsSetFunctionFromTo I t b B) (cons : Cons_d I o y s t) :
      Wt_seq_d I (Fin.cases y v) t := by
    refine kq_cons_read_l Z no na seq ⟨fn0_of_function_l kp fB,fn0_of_function_l kp ft,ab,yB,
      (cons.2 o y).mpr (.inl ⟨rfl,rfl⟩),fun i _ j _ ij x _ edge => ?_⟩
    exact (cons.2 j x).mpr (.inr ⟨i,edge,ij⟩)
  have has : ∃ x t z, M.mem x B ∧ Cons_d I o x s t ∧ Rs_pack_d I ω t z ∧ Tp_projection_d I ω ω Q F T z := by
    obtain ⟨y,yB,truth⟩ := yes
    obtain ⟨b,t,bw,ab,ft,cons⟩ := cons_exists_l I Z hw hz yB aw fB
    obtain ⟨z,_,pack,_⟩ := rs_pack_exists_l Z ba bw ft
    exact ⟨y,t,z,yB,cons,pack,(same z).mpr
      ((repr.truth_l Z (Fin.cases yB vB) (cons_seq yB ab ft cons) pack).mpr truth)⟩
  obtain ⟨y,yX,yB,b,t,z,ab,ft,cons,pack,branch⟩ :=
    kq_cons_witness_native_l Z src tr weak.sep weak.power alg rank hw hz ow aw wX cX lX jX sX
      pX qX tX ba fs real prod table pair space tree has
  exact ⟨y,yX,yB,(repr.truth_l Z (Fin.cases yB vB) (cons_seq yB ab ft cons) pack).mp ((same z).mp branch)⟩

end YesMetaZFC.SetTheory.Pmax
