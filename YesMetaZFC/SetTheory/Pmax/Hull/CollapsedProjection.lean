import YesMetaZFC.SetTheory.Pmax.Hull.SynchronizedCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding

/-! # 捕获全部树节点后的精确外部投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 把每个已捕获的分支沿实际坍塌逐项送入目标。反向沿逆初等图送回任意外部枝。
    两个方向都在背景中构造整张 ω 列的图，枝本身可以位于两个片段之外。 -/
theorem mh_collapsed_projection_l {ω X N g j K c R d S Q F T Q' F' T' : M.Domain}
    (hw : M.IsOmega ω) (trN : M.TransitiveSet N) (trK : M.TransitiveSet K)
    (src : Smem_d I c N R) (dst : Smem_d I d K S) (map : Smap_d I ω c d N K j)
    (iso : Mc_iso_d X N g) (inv : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y g)
    (wj : Rd_entry_d ω ω j) (qq : Rd_entry_d Q Q' g) (tt : Rd_entry_d T T' g)
    (space : Fseq_space_d I ω Q F) (space' : Fseq_space_d I ω Q' F') (tree : Tree_d F T)
    (capture : ∀ x, Tp_projection_d I ω ω Q F T x → ∃ q,
      M.IsSetFunctionFromTo I q ω Q ∧ M.IsLeftFunctionProjection I x q ω ω ∧
      ∀ n, M.mem n ω → ∃ s, M.mem s X ∧ M.mem s T ∧ M.IsRestrictionOf I s q n) :
    Tree_d F' T' ∧ ∀ x, Tp_projection_d I ω ω Q' F' T' x ↔ Tp_projection_d I ω ω Q F T x := by
  let kp := ZF.modelsKP Z
  let fn := fn0_function_l kp iso.function
  have qN := fn.output_mem_of_pairMember qq
  have tN := fn.output_mem_of_pairMember tt
  have qj := (inv Q Q').mpr qq
  have tj := (inv T T').mpr tt
  have nat := map.natural_l Z hw trN trK src dst (map.1.1.input_mem_of_pairMember wj)
  have node s' (hs' : M.mem s' T') : ∃ s n, M.mem n ω ∧ Rd_entry_d s' s j ∧
      M.mem s T ∧ M.IsSetFunctionFromTo I s n Q ∧ M.IsSetFunctionFromTo I s' n Q' := by
    obtain ⟨s,_,ss⟩ := map.1.1.2.2 s' (trN T' tN s' hs')
    have hs := (map.member_l I Z hw src dst ss tj).mp hs'
    obtain ⟨n,hn,fs⟩ := (space s).mp (tree.1 s hs)
    exact ⟨s,n,hn,ss,hs,fs,fn0_function_l kp ((map.function_l Z hw trN trK src dst (nat n hn) qj ss).mpr
      (fn0_of_function_l kp fs))⟩
  have tree' : Tree_d F' T' := by
    refine ⟨fun s' hs' => ?_,fun s' hs' t' ht' sub => ?_⟩
    · obtain ⟨s,n,hn,_,_,_,fs'⟩ := node s' hs'
      exact (space' s').mpr ⟨n,hn,fs'⟩
    obtain ⟨s,n,_,ss,hs,fs,fs'⟩ := node s' hs'
    obtain ⟨m,hm,ft'⟩ := (space' t').mp ht'
    have mn : M.MemberSubset m n := fun i hi => by
      obtain ⟨a,_,p,pr,pa⟩ := ft'.2.2 i hi
      exact fs'.input_mem_of_pairMember ⟨p,pr,sub p pa⟩
    obtain ⟨t,rt⟩ := ZF.exists_restriction Z I s m
    have ft := rt.isSetFunctionFromTo fs mn
    have ts : M.MemberSubset t s := (ds_restrict_iff_l I ft fs.1).mp rt
    have ht := tree.2 s hs t ((space t).mpr ⟨m,hm,ft⟩) ts
    let φ : Formula 1 4 := .existsMem (.bound 3) (.conj (Formula.subset .newest (.bound 1))
      (fn0_m (.bound 2) (.bound 3) .newest))
    let ρ : Env M 4 := ⟨fun i => [s',m,Q',T'].get i,fun _ => ω⟩
    let η : Env M 4 := ⟨fun i => [s,m,Q,T].get i,fun _ => ω⟩
    have delta : φ.IsDelta0 := .existsMem _ (.conj (.atom _ _ _) (fn0_delta_l ..))
    have read (ξ : Env M 4) : Formula.satisfies ξ φ ↔ ∃ v, M.mem v (ξ.bound 3) ∧
        M.MemberSubset v (ξ.bound 0) ∧ Fn0_d (ξ.bound 1) (ξ.bound 2) v := by
      simp only [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,fn0_sat_l Z.1]
      rfl
    have p := smap_delta_l I Z hw trN trK src dst map φ
      (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) delta ρ η
      (Fin.cases ss (Fin.cases (nat m hm) (Fin.cases qj (Fin.cases tj (fun i => Fin.elim0 i)))))
    obtain ⟨v,hv,vs,fv⟩ := (read ρ).mp (p.mpr ((read η).mpr ⟨t,ht,ts,fn0_of_function_l kp ft⟩))
    exact ((ds_restrict_iff_l I (fn0_function_l kp fv) fs'.1).mpr vs).eq Z.1
      ((ds_restrict_iff_l I ft' fs'.1).mpr sub) ▸ hv
  obtain ⟨E,cut⟩ := KP.intersection_exists_d kp X Q
  obtain ⟨k,restrict⟩ := ZF.exists_restriction Z I g E
  have kf : M.IsSetFunctionFromTo I k E Q' := fn0_function_l kp
    ((fn0_of_function_l kp (restrict.isSetFunctionFromTo fn (fun a h => ((cut a).mp h).1))).retarget_l
      (fun {a b} h => (iso.member a Q b Q' ((restrict.2 a b).mp h).2 qq).mp ((cut a).mp ((restrict.2 a b).mp h).1).2))
  refine ⟨tree',fun x => ⟨?_,?_⟩⟩
  · exact fun p => p.smap_l Z hw trN trK src dst map (map.1.1.input_mem_of_pairMember wj) qj tj space' space
  intro hp
  obtain ⟨q,fq,proj,cap⟩ := capture x hp
  have lift n (hn : M.mem n ω) : ∃ s s', M.mem s' T' ∧ M.IsRestrictionOf I s q n ∧
      M.IsSetFunctionFromTo I s' n Q' ∧ ∀ i b, Rd_entry_d i b s' → ∃ a,
        Rd_entry_d i a s ∧ Rd_entry_d a b k := by
    obtain ⟨s,sX,sT,sq⟩ := cap n hn
    obtain ⟨s',_,ss⟩ := fn.2.2 s sX
    have sj := (inv s s').mpr ss
    have sub := hw.transitive kp n hn
    have fs := sq.isSetFunctionFromTo fq sub
    have fs' := fn0_function_l kp ((map.function_l Z hw trN trK src dst (nat n hn) qj sj).mpr
      (fn0_of_function_l kp fs))
    refine ⟨s,s',(iso.member s T s' T' ss tt).mp sT,sq,fs',fun i b ib => ?_⟩
    obtain ⟨a,ab⟩ := iso.onto b (trN Q' qN b (fs'.output_mem_of_pairMember ib))
    have ia := (map.entry_l Z hw trN trK src dst (nat i (sub i (fs'.input_mem_of_pairMember ib)))
      ((inv a b).mpr ab) sj).mp ib
    exact ⟨a,ia,(restrict.2 a b).mpr ⟨(cut a).mpr ⟨fn.input_mem_of_pairMember ab,fs.output_mem_of_pairMember ia⟩,ab⟩⟩
  have range {i a} (ia : Rd_entry_d i a q) : M.mem a E := by
    have hi := fq.input_mem_of_pairMember ia
    obtain ⟨n,succ,hn⟩ := hw.1.2 i hi
    obtain ⟨s,s',_,sq,fs',rows⟩ := lift n hn
    obtain ⟨b,_,ib⟩ := fs'.2.2 i succ.predecessor_mem
    obtain ⟨a₀,i₀,ab⟩ := rows i b ib
    exact fq.1.2 i a₀ a ((sq.2 i a₀).mp i₀).2 ia ▸ kf.input_mem_of_pairMember ab
  have fe := fn0_function_l kp ((fn0_of_function_l kp fq).retarget_l (fun _ _ h => range h))
  obtain ⟨q',fq',graph⟩ := ZF.fseq_compose_l I Z kf fe
  refine ⟨q',fq',?_,proj.1,?_⟩
  · apply (tree_branch_l I Z hw space' fq').mpr
    intro n hn
    obtain ⟨s,s',hs,sq,fs',rows⟩ := lift n hn
    refine ⟨s',hs,(ds_restrict_iff_l I fs' fq'.1).mpr ?_⟩
    intro p hp
    obtain ⟨i,b,pr⟩ := fs'.1.1 p hp
    obtain ⟨a,ia,ab⟩ := rows i b ⟨p,pr,hp⟩
    obtain ⟨r,rr,rq⟩ := (graph.2 i b).mpr ⟨a,((sq.2 i a).mp ia).2,ab⟩
    exact kpair_unique_l M Z.1 rr pr ▸ rq
  · intro i a
    have put {a} (ia : Rd_entry_d i a x) : ∃ b z, Rd_entry_d i b q' ∧ KPair_d M b a z := by
      obtain ⟨v,y,iv,pair⟩ := (proj.2 i a).mp ia
      obtain ⟨b,_,vb⟩ := kf.2.2 v (range iv)
      have bj := (inv v b).mpr ((restrict.2 v b).mp vb).2
      obtain ⟨a',z,_,_,ab,aj,_⟩ := map.kpair_preimage_l Z hw trN trK src dst bj pair
      have eq := fn.1.2 a a' a ((inv a a').mp aj) ((inv a a).mp (nat a (proj.1.output_mem_of_pairMember ia)))
      exact ⟨b,z,(graph.2 i b).mpr ⟨v,iv,vb⟩,eq ▸ ab⟩
    refine ⟨put,?_⟩
    rintro ⟨b,z,ib,pair⟩
    obtain ⟨a',_,ia'⟩ := proj.1.2.2 i (fq'.input_mem_of_pairMember ib)
    obtain ⟨b',z',ib',pair'⟩ := put ia'
    have eq := fq'.1.2 i b' b ib' ib
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'

end YesMetaZFC.SetTheory.Pmax
