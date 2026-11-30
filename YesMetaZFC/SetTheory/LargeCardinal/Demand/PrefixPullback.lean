import YesMetaZFC.SetTheory.Descriptive.Coding.PrefixMap
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasurePairTree

/-! # 沿同长前缀图拉回实际二坐标树 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Tp_pull_node_d / tp_pull_node_m (ω P Q g T b) in M :=
  ⟪∃ n ∈ ω, ∃ s t v w, Fn0_d(n,ω,s) ∧ Fn0_d(n,ω,t) ∧ Fn0_d(n,P,v) ∧ Fn0_d(n,Q,w) ∧
    rd_entry0_sat_l(s,t,g) ∧ w ∈ T ∧ Td_zip_d(s,v,b) ∧ Td_zip_d(t,v,w)⟫

set_predicate Tp_prefix_pull_d / tp_prefix_pull_m (ω P Q F g T R) in M :=
  ⟪∀ b, b ∈ R ↔ b ∈ F ∧ Tp_pull_node_d(ω,P,Q,g,T,b)⟫

variable (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

/-- 原树与拉回树使用同一个标签字母表。实际分离后，按前缀图的单调性证明树封闭。 -/
theorem tp_prefix_pull_l {ω P Q F K g T : M.Domain}
    (r : Pf_map_d I ω K g) (real : Fseq_space_d I ω ω K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T) :
    ∃ R, Tree_d F R ∧ Tp_prefix_pull_d ω P Q F g T R := by
  let kp := ZF.modelsKP z
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,g,T].get i,fun _ => T⟩
  let φ : UnarySchema 5 := {code := closedₛ tp_pull_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest}
  obtain ⟨R,sep⟩ := ZF.separation_exists_d z φ ρ F
  have out : Tp_prefix_pull_d ω P Q F g T R := fun b => (sep b).trans
    (and_congr_right fun _ => readₛ tp_pull_node_sat_l z.1 (ρ.push b) ..)
  refine ⟨R,⟨fun b h => ((out b).mp h).1,?_⟩,out⟩
  intro b hb a ha ab
  obtain ⟨bF,n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,zip,zip'⟩ := (out b).mp hb
  obtain ⟨m,_,bf⟩ := (space b).mp bF
  have eq := zip.length_l z fs fv (fn0_of_function_l kp bf)
  subst m
  obtain ⟨k,kw,af⟩ := (space a).mp ha
  have ac := (ds_restrict_iff_l I af bf.1).mpr ab
  have kn : M.MemberSubset k n := fun i ik => by
    obtain ⟨p,_,ip⟩ := af.2.2 i ik
    exact bf.input_mem_of_pairMember ((ac.2 i p).mp ip).2
  obtain ⟨s₀,sc⟩ := ZF.exists_restriction z I s k
  obtain ⟨v₀,vc⟩ := ZF.exists_restriction z I v k
  obtain ⟨w₀,wc⟩ := ZF.exists_restriction z I w k
  have sf := fn0_function_l kp fs
  have tf := fn0_function_l kp ft
  have wf := fn0_function_l kp fw
  have s₁ := sc.isSetFunctionFromTo sf kn
  have v₁ := vc.isSetFunctionFromTo (fn0_function_l kp fv) kn
  have w₁ := wc.isSetFunctionFromTo wf kn
  have sub := (ds_restrict_iff_l I s₁ sf.1).mp sc
  obtain ⟨t₀,_,st₀⟩ := r.function.2.2 s₀ ((real s₀).mpr ⟨k,kw,s₁⟩)
  have t₁ := r.length s₀ t₀ k st₀ kw (fn0_of_function_l kp s₁)
  have tc := (ds_restrict_iff_l I (fn0_function_l kp t₁) tf.1).mpr (r.mono _ _ _ _ st₀ st sub)
  have wt := tree.2 w wT w₀ ((space w₀).mpr ⟨k,kw,w₁⟩) ((ds_restrict_iff_l I w₁ wf.1).mp wc)
  exact (out a).mpr ⟨ha,k,kw,s₀,t₀,v₀,w₀,fn0_of_function_l kp s₁,t₁,fn0_of_function_l kp v₁,
    fn0_of_function_l kp w₁,st₀,wt,zip.restrict_l z sc vc ac,zip'.restrict_l z tc vc wc⟩

/-- 每层截面按原标签词逐点相同，允许任意长度，包括内部非标准有限长度。 -/
theorem Tp_prefix_pull_d.fiber_l {ω P Q F g T R n s t v : M.Domain}
    (r : Tp_prefix_pull_d ω P Q F g T R) (map : M.IsSetFunction I g)
    (space : Fseq_space_d I ω Q F) (pair : M.IsCartesianProduct I Q ω P)
    (nw : M.mem n ω) (fs : Fn0_d n ω s) (ft : Fn0_d n ω t) (fv : Fn0_d n P v)
    (st : Rd_entry_d s t g) :
    (∃ b, M.mem b R ∧ Fn0_d n Q b ∧ Td_zip_d s v b) ↔
    (∃ b, M.mem b T ∧ Fn0_d n Q b ∧ Td_zip_d t v b) := by
  constructor
  · rintro ⟨b,bR,fb,zip⟩
    obtain ⟨_,m,_,s₀,t₀,v₀,w,fs₀,ft₀,fv₀,fw,st₀,wT,z₀,z₁⟩ := (r b).mp bR
    have eq := z₀.length_l z fs₀ fv₀ fb
    subst m
    have ⟨a,c⟩ := (zip.subset_l z fs fv fb z₀).mp (fun _ h => h)
    have ⟨a',c'⟩ := (z₀.subset_l z fs₀ fv₀ fb zip).mp (fun _ h => h)
    have es := z.1.eq_of_same_members s s₀ (fun x => ⟨a x,a' x⟩)
    have ev := z.1.eq_of_same_members v v₀ (fun x => ⟨c x,c' x⟩)
    subst s₀ v₀
    have et := map.2 s t₀ t st₀ st
    exact ⟨w,wT,fw,et ▸ z₁⟩
  · rintro ⟨w,wT,fw,zip⟩
    obtain ⟨b,fb,z₀⟩ := td_zip_exists_l z pair fs fv
    exact ⟨b,(r b).mpr ⟨(space b).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP z) fb⟩,
      n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,z₀,zip⟩,fb,z₀⟩

end YesMetaZFC.SetTheory.LargeCardinal
