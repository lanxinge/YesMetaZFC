import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePrefix
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateWitness
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.Pmax.Iteration.LocalTheory

section _merged_0_TemplatePullback
/-! # 在实际传递工作模型中构造有限词域及子模板拉回树 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 使用模型自己的幂集和分离回收母背景的全部有限词。有限图闭包保证没有遗漏。 -/
theorem kq_fseq_native_l {X c R ω Q : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (power : ∀ A, ∃ P, (smdl_structure_l I (R := R) src.1.2.1).IsPowerSetOf P A)
    (alg : Sc_algebra_d X) (hw : M.IsOmega ω) (wX : M.mem ω X) (qX : M.mem Q X) :
    ∃ F, M.mem F X ∧ Fseq_space_d I ω Q F := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  obtain_dep ⟨D,dX,prod⟩ := alg.product ω Q wX qX
  let d : N.Domain := ⟨D,dX⟩
  obtain_dep ⟨P,pow⟩ := power d
  have mem (x y : N.Domain) := smem_member_l I src.1 src.2 x y
  have inside (x : N.Domain) (sub : M.MemberSubset x.val D) : M.mem x.val P.val :=
    (mem x P).mp ((pow x).mpr fun y yx => (mem y d).mpr (sub y.val ((mem y x).mp yx)))
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 3) (.bound 1))}
  let ρ : Env N 2 := ⟨Fin.cases ⟨ω,wX⟩ (fun _ => ⟨Q,qX⟩),fun _ => d⟩
  obtain_dep ⟨F,fX,read⟩ := kq_separate_delta_l Z src tr sep φ (by
    simp only [schema_read, φ]
    exact .existsMem _ (fn0_delta_l ..)) ρ P
  have eval x : φ.denote (image_env_l (Subtype.val : N.Domain → M.Domain) ρ) x ↔
      ∃ n, M.mem n ω ∧ Fn0_d n Q x := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]
    rfl
  refine ⟨F,fX,fun f => ⟨?_,?_⟩⟩
  · intro h
    obtain_dep ⟨n,nw,ff⟩ := (eval f).mp ((read f).mp h).2
    exact ⟨n,nw,fn0_function_l kp ff⟩
  · rintro ⟨n,nw,ff⟩
    have fN := sc_finite_function_l kp hw tr alg.pair alg.union wX (tr Q qX) nw (fn0_of_function_l kp ff)
    have fD : M.MemberSubset f D := fun p hp => (prod p).mpr (by
      obtain_dep ⟨i,hi,a,ha,code⟩ := (fn0_of_function_l kp ff).1 p hp
      exact ⟨i,hw.transitive kp n nw i hi,a,ha,code⟩)
    exact (read f).mpr ⟨inside ⟨f,fN⟩ fD,(eval f).mpr ⟨n,nw,fn0_of_function_l kp ff⟩⟩

private set_predicate Kq_zip0_d / kq_zip0_m (n X P Q s v b) in M :=
  ⟪∀ i ∈ n, ∀ p ∈ Q, rd_entry0_sat_l(i,p,b) ↔ ∃ x ∈ X, ∃ y ∈ P,
    rd_entry0_sat_l(i,x,s) ∧ rd_entry0_sat_l(i,y,v) ∧ kpair0_sat_l(p,x,y)⟫

private theorem kq_zip0_delta_l {d} (n X P Q s v b : Term d) : (kq_zip0_m n X P Q s v b).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))))

private theorem kq_zip0_iff_l {n X P Q s v b : M.Domain} (pair : M.IsCartesianProduct I Q X P)
    (fs : Fn0_d n X s) (fv : Fn0_d n P v) (fb : Fn0_d n Q b) :
    Kq_zip0_d n X P Q s v b ↔ Td_zip_d s v b := by
  constructor
  · intro h i p
    constructor
    · intro ip
      obtain_dep ⟨x,_,y,_,ix,iy,code⟩ := (h i (fb.bound_l ip).1 p (fb.bound_l ip).2).mp ip
      exact ⟨x,y,ix,iy,code⟩
    · rintro ⟨x,y,ix,iy,code⟩
      have xX := (fs.bound_l ix).2
      have yP := (fv.bound_l iy).2
      exact (h i (fs.bound_l ix).1 p ((pair p).mpr ⟨x,xX,y,yP,code⟩)).mpr ⟨x,xX,y,yP,ix,iy,code⟩
  · intro h i _ p _
    exact (h i p).trans ⟨fun ⟨x,y,ix,iy,code⟩ =>
      ⟨x,(fs.bound_l ix).2,y,(fv.bound_l iy).2,ix,iy,code⟩,
      fun ⟨x,_,y,_,ix,iy,code⟩ => ⟨x,y,ix,iy,code⟩⟩

private set_predicate Kq_pull_node_d / kq_pull_node_m (ω P Q K H g T b) in M :=
  ⟪∃ n ∈ ω, ∃ s ∈ K, ∃ t ∈ K, ∃ v ∈ H, ∃ w ∈ T,
    Fn0_d(n,ω,s) ∧ Fn0_d(n,ω,t) ∧ Fn0_d(n,P,v) ∧ Fn0_d(n,Q,b) ∧ Fn0_d(n,Q,w) ∧
    rd_entry0_sat_l(s,t,g) ∧ Kq_zip0_d(n,ω,P,Q,s,v,b) ∧ Kq_zip0_d(n,ω,P,Q,t,v,w)⟫

private theorem kq_pull_node_delta_l {d} (ω P Q K H g T b : Term d) :
    (kq_pull_node_m ω P Q K H g T b).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  exact .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (kq_zip0_delta_l ..) (kq_zip0_delta_l ..)))))))

/-- 在同一个模型中分离出拉回树。有限词图及节点的逐位配对在母背景中保持原值。 -/
theorem kq_pullback_native_l {X c R ω P Q K g T : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (power : ∀ A, ∃ P, (smdl_structure_l I (R := R) src.1.2.1).IsPowerSetOf P A)
    (alg : Sc_algebra_d X) (hw : M.IsOmega ω) (wX : M.mem ω X)
    (pX : M.mem P X) (qX : M.mem Q X) (kX : M.mem K X) (gX : M.mem g X) (tX : M.mem T X)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω ω K)
    (map : Pf_map_d I ω K g) (tree : ∃ F, Fseq_space_d I ω Q F ∧ Tree_d F T) :
    ∃ F U, Fseq_space_d I ω Q F ∧ M.mem U X ∧ Tree_d F U ∧ Tp_prefix_pull_d ω P Q F g T U := by
  obtain_dep ⟨F,fX,space⟩ := kq_fseq_native_l Z src tr sep power alg hw wX qX
  obtain_dep ⟨H,hX,labels⟩ := kq_fseq_native_l Z src tr sep power alg hw wX pX
  obtain_dep ⟨F₀,w₀,t₀⟩ := tree
  have eq := Z.1.eq_of_same_members F₀ F fun u => (w₀ u).trans (space u).symm
  subst F₀
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 7 := ⟨fun i => [⟨ω,wX⟩,⟨P,pX⟩,⟨Q,qX⟩,⟨K,kX⟩,⟨H,hX⟩,⟨g,gX⟩,⟨T,tX⟩].get i,
    fun _ => ⟨T,tX⟩⟩
  let φ : UnarySchema 7 := {
    code := closedₛ kq_pull_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest }
  obtain_dep ⟨U,uX,spec⟩ := kq_separate_delta_l Z src tr sep φ (by
    simp only [schema_read, φ]
    exact kq_pull_node_delta_l ..) ρ ⟨F,fX⟩
  have read b (bF : M.mem b F) : Kq_pull_node_d ω P Q K H g T b ↔ Tp_pull_node_d ω P Q g T b := by
    constructor
    · rintro ⟨n,nw,s,_,t,_,v,_,w,wt,fs,ft,fv,fb,fw,st,bz,wz⟩
      exact_pack ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wt,(kq_zip0_iff_l Z pair fs fv fb).mp bz,
        (kq_zip0_iff_l Z pair ft fv fw).mp wz⟩
    · rintro ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wt,bz,wz⟩
      obtain_dep ⟨m,_,fb⟩ := (space b).mp bF
      have eq := bz.length_l Z fs fv (fn0_of_function_l kp fb)
      subst m
      have fb₀ := fn0_of_function_l kp fb
      exact_pack ⟨n,nw,s,map.function.input_mem_of_pairMember st,t,map.function.output_mem_of_pairMember st,
        v,(labels v).mpr ⟨n,nw,fn0_function_l kp fv⟩,w,wt,fs,ft,fv,fb₀,fw,st,
        (kq_zip0_iff_l Z pair fs fv fb₀).mpr bz,(kq_zip0_iff_l Z pair ft fv fw).mpr wz⟩
  let η : Env M 7 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have sat b : φ.denote η b ↔ Kq_pull_node_d ω P Q K H g T b :=
    readₛ kq_pull_node_sat_l Z.1 (η.push b) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
  have pull : Tp_prefix_pull_d ω P Q F g T U := fun b =>
    (spec b).trans (and_congr_right fun bF => (sat b).trans (read b bF))
  obtain_dep ⟨V,vTree,vSpec⟩ := tp_prefix_pull_l Z map words space t₀
  have eq := Z.1.eq_of_same_members U V fun b => (pull b).trans (vSpec b).symm
  exact_pack ⟨F,U,space,uX,eq.symm ▸ vTree,pull⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplatePullback

section _merged_1_TemplateExistential
/-! # 固定其余参数后，从子模板的实际拉回树回收绑定值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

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
  obtain_dep ⟨j,left⟩ := tp_left_l I Z pair
  obtain_dep ⟨x,fx,rows⟩ := ZF.fseq_compose_l I Z left.1 fq
  have proj := (left.projection_l I Z fq).mp rows
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 4 := ⟨fun i => [⟨ω,wX⟩,⟨P,pX⟩,⟨Q,qX⟩,⟨q,bX⟩].get i,fun _ => ⟨q,bX⟩⟩
  let φ : UnarySchema 4 := {code := closedₛ kq_left_entry_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest}
  have δ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))))))
  obtain_dep ⟨y,yX,spec⟩ := kq_separate_delta_l Z src tr sep φ δ ρ ⟨L,lX⟩
  let η : Env M 4 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have read e : φ.denote η e ↔ Kq_left_entry_d ω P Q q e :=
    readₛ kq_left_entry_sat_l Z.1 (η.push e) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have eq : y = x := Z.1.eq_of_same_members _ _ fun e => by
    constructor
    · intro h
      obtain_dep ⟨i,_,a,_,ia,p,_,b,_,ip,pab⟩ := (read e).mp ((spec e).mp h).2
      obtain_dep ⟨e',ea,he⟩ := (proj.2 i a).mpr ⟨p,b,ip,pab⟩
      exact ((I).unique ea ia) ▸ he
    · intro h
      obtain_dep ⟨i,a,ia⟩ := fx.1.1 e h
      have edge : Rd_entry_d i a x := ⟨e,ia,h⟩
      obtain_dep ⟨p,b,ip,pab⟩ := (proj.2 i a).mp edge
      have iw := fx.input_mem_of_pairMember edge
      have aw := fx.output_mem_of_pairMember edge
      have pQ := fq.output_mem_of_pairMember ip
      obtain_dep ⟨a',_,b',b'P,p'⟩ := (pair p).mp pQ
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
  obtain_dep ⟨K,kX,words⟩ := kq_fseq_native_l Z src tr sep power alg hw wX wX
  obtain_dep ⟨g,gX,map,eval⟩ := kq_prefix_graph_l Z src tr sep alg hw hz ow aw wX cX lX jX sX kX ba fs reals table words
  obtain_dep ⟨F',U,space',uX,trU,pull⟩ :=
    kq_pullback_native_l Z src tr sep power alg hw wX pX qX kX gX tX pair words map ⟨F,space,tree⟩
  have eq := Z.1.eq_of_same_members F' F fun q => (space' q).trans (space q).symm
  subst F'
  obtain_dep ⟨x,t,z,xB,cons,pack,h⟩ := has
  have fx := fn0_of_function_l kp ((ba.2 x).mp xB)
  obtain_dep ⟨q,fq,qU,_⟩ := (pull.projection_l Z map hw words space pair fx pack.1.1 (eval x t z xB cons pack)).mpr h
  obtain_dep ⟨r,rX,fr,rU⟩ := mh_branch_rank_capture_l Z src tr hw rank wX qX uX space trU ⟨q,fq,qU⟩
  obtain_dep ⟨y,yX,left⟩ := kq_left_real_l Z src tr sep wX pX qX lX rX fr pair prod
  have yB := (ba.2 y).mpr left.1
  have tail := (fn0_function_l kp fs).mono_target_l I (fun r hr => (ba.2 r).mpr (fn0_function_l kp (reals r hr)))
  obtain_dep ⟨b,t,bw,ab,ft,cons⟩ := cons_exists_l I Z hw hz yB aw tail
  obtain_dep ⟨u,_,pack,_⟩ := rs_pack_exists_l Z ba bw ft
  exact_pack ⟨y,yX,yB,b,t,u,ab,ft,cons,pack,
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
  obtain_dep ⟨kpX,weak,_,_,th,_⟩ := il_source_theory_l Z wf hw src tr theory
  have alg := th.algebra_l I kp tr src
  obtain_dep ⟨s,sX,seq⟩ := kq_sequence_mem_l Z src tr kpX v vX
  obtain_dep ⟨o,hz,ow⟩ := hw.1.1
  have no : Num_d 0 o := hz
  obtain_dep ⟨a,na⟩ := num_exists_l kp n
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
    obtain_dep ⟨y,yB,truth⟩ := yes
    obtain_dep ⟨b,t,bw,ab,ft,cons⟩ := cons_exists_l I Z hw hz yB aw fB
    obtain_dep ⟨z,_,pack,_⟩ := rs_pack_exists_l Z ba bw ft
    exact_pack ⟨y,t,z,yB,cons,pack,(same z).mpr
      ((repr.truth_l Z (Fin.cases yB vB) (cons_seq yB ab ft cons) pack).mpr truth)⟩
  obtain_dep ⟨y,yX,yB,b,t,z,ab,ft,cons,pack,branch⟩ :=
    kq_cons_witness_native_l Z src tr weak.sep weak.power alg rank hw hz ow aw wX cX lX jX sX
      pX qX tX ba fs real prod table pair space tree has
  exact ⟨y,yX,yB,(repr.truth_l Z (Fin.cases yB vB) (cons_seq yB ab ft cons) pack).mp ((same z).mp branch)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateExistential
