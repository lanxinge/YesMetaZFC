import YesMetaZFC.SetTheory.Pmax.Parameter.TemplatePrefix
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! # 在实际传递工作模型中构造有限词域及子模板拉回树 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 使用模型自己的幂集和分离回收母背景的全部有限词。有限图闭包保证没有遗漏。 -/
theorem kq_fseq_native_l {X c R ω Q : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (power : ∀ A, ∃ P, (smdl_structure_l I (R := R) src.1.2.1).IsPowerSetOf P A)
    (alg : Sc_algebra_d X) (hw : M.IsOmega ω) (wX : M.mem ω X) (qX : M.mem Q X) :
    ∃ F, M.mem F X ∧ Fseq_space_d I ω Q F := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  obtain ⟨D,dX,prod⟩ := alg.product ω Q wX qX
  let d : N.Domain := ⟨D,dX⟩
  obtain ⟨P,pow⟩ := power d
  have mem (x y : N.Domain) := smem_member_l I src.1 src.2 x y
  have inside (x : N.Domain) (sub : M.MemberSubset x.val D) : M.mem x.val P.val :=
    (mem x P).mp ((pow x).mpr fun y yx => (mem y d).mpr (sub y.val ((mem y x).mp yx)))
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 3) (.bound 1))}
  let ρ : Env N 2 := ⟨Fin.cases ⟨ω,wX⟩ (fun _ => ⟨Q,qX⟩),fun _ => d⟩
  obtain ⟨F,fX,read⟩ := kq_separate_delta_l Z src tr sep φ (by
    simp only [schema_read, φ]
    exact .existsMem _ (fn0_delta_l ..)) ρ P
  have eval x : φ.denote (image_env_l (Subtype.val : N.Domain → M.Domain) ρ) x ↔
      ∃ n, M.mem n ω ∧ Fn0_d n Q x := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]
    rfl
  refine ⟨F,fX,fun f => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨n,nw,ff⟩ := (eval f).mp ((read f).mp h).2
    exact ⟨n,nw,fn0_function_l kp ff⟩
  · rintro ⟨n,nw,ff⟩
    have fN := sc_finite_function_l kp hw tr alg.pair alg.union wX (tr Q qX) nw (fn0_of_function_l kp ff)
    have fD : M.MemberSubset f D := fun p hp => (prod p).mpr (by
      obtain ⟨i,hi,a,ha,code⟩ := (fn0_of_function_l kp ff).1 p hp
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
      obtain ⟨x,_,y,_,ix,iy,code⟩ := (h i (fb.bound_l ip).1 p (fb.bound_l ip).2).mp ip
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
  obtain ⟨F,fX,space⟩ := kq_fseq_native_l Z src tr sep power alg hw wX qX
  obtain ⟨H,hX,labels⟩ := kq_fseq_native_l Z src tr sep power alg hw wX pX
  obtain ⟨F₀,w₀,t₀⟩ := tree
  have eq := Z.1.eq_of_same_members F₀ F fun u => (w₀ u).trans (space u).symm
  subst F₀
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 7 := ⟨fun i => [⟨ω,wX⟩,⟨P,pX⟩,⟨Q,qX⟩,⟨K,kX⟩,⟨H,hX⟩,⟨g,gX⟩,⟨T,tX⟩].get i,
    fun _ => ⟨T,tX⟩⟩
  let φ : UnarySchema 7 := {
    code := closedₛ kq_pull_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest }
  obtain ⟨U,uX,spec⟩ := kq_separate_delta_l Z src tr sep φ (by
    simp only [schema_read, φ]
    exact kq_pull_node_delta_l ..) ρ ⟨F,fX⟩
  have read b (bF : M.mem b F) : Kq_pull_node_d ω P Q K H g T b ↔ Tp_pull_node_d ω P Q g T b := by
    constructor
    · rintro ⟨n,nw,s,_,t,_,v,_,w,wt,fs,ft,fv,fb,fw,st,bz,wz⟩
      exact ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wt,(kq_zip0_iff_l Z pair fs fv fb).mp bz,
        (kq_zip0_iff_l Z pair ft fv fw).mp wz⟩
    · rintro ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wt,bz,wz⟩
      obtain ⟨m,_,fb⟩ := (space b).mp bF
      have eq := bz.length_l Z fs fv (fn0_of_function_l kp fb)
      subst m
      have fb₀ := fn0_of_function_l kp fb
      exact ⟨n,nw,s,map.function.input_mem_of_pairMember st,t,map.function.output_mem_of_pairMember st,
        v,(labels v).mpr ⟨n,nw,fn0_function_l kp fv⟩,w,wt,fs,ft,fv,fb₀,fw,st,
        (kq_zip0_iff_l Z pair fs fv fb₀).mpr bz,(kq_zip0_iff_l Z pair ft fv fw).mpr wz⟩
  let η : Env M 7 := image_env_l (Subtype.val : N.Domain → M.Domain) ρ
  have sat b : φ.denote η b ↔ Kq_pull_node_d ω P Q K H g T b :=
    readₛ kq_pull_node_sat_l Z.1 (η.push b) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
  have pull : Tp_prefix_pull_d ω P Q F g T U := fun b =>
    (spec b).trans (and_congr_right fun bF => (sat b).trans (read b bF))
  obtain ⟨V,vTree,vSpec⟩ := tp_prefix_pull_l Z map words space t₀
  have eq := Z.1.eq_of_same_members U V fun b => (pull b).trans (vSpec b).symm
  exact ⟨F,U,space,uX,eq.symm ▸ vTree,pull⟩

end YesMetaZFC.SetTheory.Pmax
