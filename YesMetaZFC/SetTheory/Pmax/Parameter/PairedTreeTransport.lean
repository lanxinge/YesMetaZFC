import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeRank
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding
import YesMetaZFC.SetTheory.Card.BoundedComparison

section _merged_0_PairedTreeCertificate
/-! # 同步树排斥秩的有界检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
/-- 秩图覆盖两树的全部同步前缀，且在两侧同时增长一步时严格下降。 -/
set_predicate Ka_rank_d / ka_rank_m (ω P Q T U D α H) in M using kp, kp.1 :=
  ⟪KP.ord0_sat_l(α) ∧ Fn0_d(D,α,H) ∧
    (∀ s ∈ T, ∀ t ∈ U, ∀ n ∈ ω, Ka_match_d(ω,P,Q,n,s,t) → ∃ p ∈ D, kpair0_sat_l(p,s,t)) ∧
    ∀ p ∈ D, ∀ q ∈ D, ∀ a ∈ α, ∀ b ∈ α, rd_entry0_sat_l(p,a,H) → rd_entry0_sat_l(q,b,H) →
      Ka_step_d(ω,P,Q,T,U,p,q) → b ∈ a⟫

theorem ka_rank_delta_l {n} (ω P Q T U D α H : Term n) : (ka_rank_m ω P Q T U D α H).IsDelta0 := by
  refine .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) (.conj ?_ ?_))
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.imp (ka_match_delta_l ..) (.existsMem _ (kpair0_delta_l ..)))))
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.imp (ka_step_delta_l ..) (.mem ..)))))))

private set_predicate Ka_branch_node_d / ka_branch_node_m (P Q T U f g n p) in M :=
  ⟪∃ s ∈ T, ∃ t ∈ U, kpair0_sat_l(p,s,t) ∧ Fn0_d(n,P,s) ∧ Fn0_d(n,Q,t) ∧ s ⊆ f ∧ t ⊆ g⟫

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 从两条争夺同一实数的分支取实际同步前缀图，其秩值构成实际序数下降列。 -/
theorem Ka_rank_d.no_overlap_l {ω P Q F G T U D α H x : M.Domain}
    (rank : Ka_rank_d ω P Q T U D α H) (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G)
    (pos : Tp_projection_d I ω ω P F T x) : ¬ Tp_projection_d I ω ω Q G U x := by
  rintro ⟨g,fg,bg,xg⟩
  obtain_dep ⟨f,ff,bf,xf⟩ := pos
  let ρ : Env M 6 := ⟨fun i => [P,Q,T,U,f,g].get i,fun _ => ω⟩
  let φ : BinarySchema 6 := {
    code := closedₛ ka_branch_node_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  have sat n p : φ.denote ρ n p ↔ Ka_branch_node_d P Q T U f g n p := readₛ ka_branch_node_sat_l Z.1 ..
  obtain_dep ⟨J,fj,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := D)
    (fun n nw => by
      obtain_dep ⟨s,st,rs⟩ := (tree_branch_l I Z hw space ff).mp bf n nw
      obtain_dep ⟨t,tu,rt⟩ := (tree_branch_l I Z hw space' fg).mp bg n nw
      have fs := rs.isSetFunctionFromTo ff (hw.transitive kp n nw)
      have ft := rt.isSetFunctionFromTo fg (hw.transitive kp n nw)
      have sf := (ds_restrict_iff_l I fs ff.1).mp rs
      have tg := (ds_restrict_iff_l I ft fg.1).mp rt
      obtain_dep ⟨p,_,pq⟩ := rank.2.2.1 s st t tu n nw (ka_branch_prefix_l Z fs ft sf tg ff fg xf xg)
      exact ⟨p,(sat n p).mpr ⟨s,st,t,tu,pq,fn0_of_function_l kp fs,fn0_of_function_l kp ft,sf,tg⟩⟩)
    (fun n _ p q np nq => by
      obtain_dep ⟨s,_,t,_,pq,fs,ft,sf,tg⟩ := (sat n p).mp np
      obtain_dep ⟨v,_,w,_,qr,fv,fw,vf,wg⟩ := (sat n q).mp nq
      have sv := ((ds_restrict_iff_l I (fn0_function_l kp fs) ff.1).mpr sf).eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fv) ff.1).mpr vf)
      have tw := ((ds_restrict_iff_l I (fn0_function_l kp ft) fg.1).mpr tg).eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fw) fg.1).mpr wg)
      exact kpair_unique_l M Z.1 (sv ▸ tw ▸ pq) qr)
    (fun n p nw np => by
      obtain_dep ⟨s,st,t,tu,pair,fs,ft,sf,tg⟩ := (sat n p).mp np
      obtain_dep ⟨q,qd,code⟩ := rank.2.2.1 s st t tu n nw
        (ka_branch_prefix_l Z (fn0_function_l kp fs) (fn0_function_l kp ft) sf tg ff fg xf xg)
      exact kpair_unique_l M Z.1 code pair ▸ qd)
  obtain_dep ⟨R,fr,comp⟩ := ZF.fseq_compose_l I Z (fn0_function_l kp rank.2.1) fj
  obtain_dep ⟨E,wf,edges⟩ := wf_membership_l Z α
  apply wf_no_desc_l Z hw wf (fn0_of_function_l kp fr)
  intro i j a b ij ia jb
  obtain_dep ⟨p,ip,pa⟩ := (comp.2 i a).mp ia
  obtain_dep ⟨q,jq,qb⟩ := (comp.2 j b).mp jb
  obtain_dep ⟨s,st,t,tu,pair,fs,ft,sf,tg⟩ := (sat i p).mp ((read i p).mp ip).2
  obtain_dep ⟨v,vt,w,wu,code,fv,fw,vf,wg⟩ := (sat j q).mp ((read j q).mp jq).2
  have sub : M.MemberSubset i j := fun i hi => (ij i).mpr (.inl hi)
  have sv := ds_prefix_mono_l I (fn0_function_l kp fs) (fn0_function_l kp fv).1
    ((ds_restrict_iff_l I (fn0_function_l kp fs) ff.1).mpr sf)
    ((ds_restrict_iff_l I (fn0_function_l kp fv) ff.1).mpr vf) sub
  have tw := ds_prefix_mono_l I (fn0_function_l kp ft) (fn0_function_l kp fw).1
    ((ds_restrict_iff_l I (fn0_function_l kp ft) fg.1).mpr tg)
    ((ds_restrict_iff_l I (fn0_function_l kp fw) fg.1).mpr wg) sub
  have iw := fj.input_mem_of_pairMember ip
  have jw := fj.input_mem_of_pairMember jq
  have step : Ka_step_d ω P Q T U p q := ⟨s,st,t,tu,v,vt,w,wu,pair,code,
    ⟨i,iw,j,jw,fs,fv,ij,sv⟩,⟨i,iw,j,jw,ft,fw,ij,tw⟩⟩
  have pd := fj.output_mem_of_pairMember ip
  have qd := fj.output_mem_of_pairMember jq
  have aα := fr.output_mem_of_pairMember ia
  have bα := fr.output_mem_of_pairMember jb
  exact (edges b a).mpr ⟨bα,aα,rank.2.2.2 p pd q qd a aα b bα pa qb step⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PairedTreeCertificate

section _merged_1_PairedTreeTransport
/-! # 同步树排斥秩在实际坍塌与初等图中的运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 同步节点是两树的积的子集。秩满到其序数界，所以只需原极限基数的遗传大小预算。 -/
theorem ka_rank_hmem_l {ω θ K P Q F G T U Γ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (card : M.IsCardinal I θ)
    (hK : H_d I θ K) (tK : M.mem T K) (uK : M.mem U K)
    (pair : M.IsCartesianProduct I P ω Γ) (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G)
    (tree : Tree_d F T) (tree' : Tree_d G U)
    (no : ∀ x, Tp_projection_d I ω ω P F T x → ¬ Tp_projection_d I ω ω Q G U x) :
    ∃ D α H, M.mem D K ∧ M.mem α K ∧ M.mem H K ∧ Ka_rank_d ω P Q T U D α H := by
  obtain_dep ⟨D,α,H,nodes,oα,fn,onto,drop⟩ := ka_paired_rank_l Z hw dc pair space space' tree tree' no
  obtain_dep ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I T U
  have small := ZF.h_product_limit_l Z hw lim wθ hK tK uK prod
  have dK := ZF.h_subsets_l I Z lim hK small D fun p pd => by
    obtain_dep ⟨s,st,t,tu,_,_,pq,_⟩ := (nodes p).mp pd
    exact (prod p).mpr ⟨s,st,t,tu,pq⟩
  obtain_dep ⟨μ,μθ,dμ⟩ := ZF.hmem_size_l I Z ((hK D).mp dK)
  obtain_dep ⟨g,gg⟩ := ZF.ordinal_image_bound_l I Z (lim.1.mem μθ) dμ fn onto
  have aθ : M.mem α θ := by
    rcases oα.trichotomy Z.1 lim.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp α θ) with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z card μθ ⟨g,Z.1.eq_of_same_members α θ eq ▸ gg⟩).elim
    · exact lt
    · obtain_dep ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (oα.transitive.memberSubset gt)
      exact (ZF.cardinal_not_le_member_l I Z card μθ (ZF.exists_compositionInjection Z I ff gg)).elim
  have aK := ZF.h_ordinal_l I Z lim hK aθ
  obtain_dep ⟨Y,pro⟩ := ZF.exists_cartesianProduct Z I D α
  have hH := ZF.h_subsets_l I Z lim hK (ZF.h_product_limit_l Z hw lim wθ hK dK aK pro) H fun p ph => by
    obtain_dep ⟨a,b,pair⟩ := fn.1.1 p ph
    exact (pro p).mpr ⟨a,fn.input_mem_of_pairMember ⟨p,pair,ph⟩,b,fn.output_mem_of_pairMember ⟨p,pair,ph⟩,pair⟩
  refine_pack ⟨D,α,H,dK,aK,hH,oα,fn0_of_function_l kp fn,?_,fun p _ q _ a _ b _ => drop p q a b⟩
  intro s st t tu n nw sync
  obtain_dep ⟨p,pt⟩ := (I).total s t
  exact ⟨p,(nodes p).mpr ⟨s,st,t,tu,n,nw,pt,sync⟩,pt⟩

/-- 对实际初等图，若完整目标行已传递，秩证书覆盖其中全部同步前缀。 -/
theorem ka_rank_move_l {ω X c R Y d S j P Q T U D α H P' Q' T' U' D' α' H' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j) (dd : Rd_entry_d D D' j)
    (aa : Rd_entry_d α α' j) (hh : Rd_entry_d H H' j) :
    Ka_rank_d ω P Q T U D α H ↔ Ka_rank_d ω P' Q' T' U' D' α' H' := by
  let ρ : Env M 8 := ⟨fun i => [ω,P,Q,T,U,D,α,H].get i,fun _ => ω⟩
  let σ : Env M 8 := ⟨fun i => [ω,P',Q',T',U',D',α',H'].get i,fun _ => ω⟩
  let φ := ka_rank_m (.bound (0 : Fin 8)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have move := smap_delta_l I Z hw trX trY src dst map φ
    (ka_rank_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) (ka_rank_delta_l ..) ρ σ
    (Fin.cases ww (Fin.cases pp (Fin.cases qq (Fin.cases tt (Fin.cases uu (Fin.cases dd (Fin.cases aa
      (Fin.cases hh (fun i => Fin.elim0 i)))))))))
  exact (ka_rank_sat_l kp ρ ..).symm.trans (move.trans (ka_rank_sat_l kp σ ..))

/-- 从 Hθ 中的实际秩证书反射存在。共用时钟与两个树的逆像取自同一个坍塌图。 -/
theorem ka_rank_collapse_l {ω θ N c R K d S j P Q T U P' Q' T' U' D α H : M.Domain}
    (hw : M.IsOmega ω) (hK : H_d I θ K) (trN : M.TransitiveSet N)
    (src : Smem_d I c N R) (dst : Smem_d I d K S) (map : Smap_d I ω c d N K j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j)
    (dK : M.mem D K) (aK : M.mem α K) (hH : M.mem H K) (rank : Ka_rank_d ω P' Q' T' U' D α H) :
    ∃ E β J, M.mem E N ∧ M.mem β N ∧ M.mem J N ∧ Ka_rank_d ω P Q T U E β J := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let W := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 5 := ⟨fun i => [⟨ω,f.input_mem_of_pairMember ww⟩,⟨P,f.input_mem_of_pairMember pp⟩,
    ⟨Q,f.input_mem_of_pairMember qq⟩,⟨T,f.input_mem_of_pairMember tt⟩,⟨U,f.input_mem_of_pairMember uu⟩].get i,
    fun _ => ⟨ω,f.input_mem_of_pairMember ww⟩⟩
  let σ : Env W 5 := ⟨fun i => [⟨ω,f.output_mem_of_pairMember ww⟩,⟨P',f.output_mem_of_pairMember pp⟩,
    ⟨Q',f.output_mem_of_pairMember qq⟩,⟨T',f.output_mem_of_pairMember tt⟩,⟨U',f.output_mem_of_pairMember uu⟩].get i,
    fun _ => ⟨ω,f.output_mem_of_pairMember ww⟩⟩
  let φ := ka_rank_m (.bound (3 : Fin 8)) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := ka_rank_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have delta : φ.IsDelta0 := ka_rank_delta_l ..
  have witness : Formula.satisfies (((σ.push ⟨D,dK⟩).push ⟨α,aK⟩).push ⟨H,hH⟩) φ := by
    apply (smem_delta_image_l I dst (ZF.h_transitive_l I Z hK) delta _).mpr
    exact (ka_rank_sat_l kp _ ..).mpr rank
  have move := smap_source_l I Z hw src.1 dst.1 map (.existsE (.existsE (.existsE φ))) closed ρ σ
    (Fin.cases ww (Fin.cases pp (Fin.cases qq (Fin.cases tt (Fin.cases uu (fun i => Fin.elim0 i))))))
  have exists₀ := move.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨⟨D,dK⟩,
    (Formula.satisfies_exists_iff ..).mpr ⟨⟨α,aK⟩,(Formula.satisfies_exists_iff ..).mpr ⟨⟨H,hH⟩,witness⟩⟩⟩)
  simp only [Formula.satisfies_exists_iff] at exists₀
  obtain_dep ⟨E,b,J,h⟩ := exists₀
  exact_pack ⟨E.val,b.val,J.val,E.property,b.property,J.property,
    (ka_rank_sat_l kp _ ..).mp ((smem_delta_image_l I src trN delta _).mp h)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PairedTreeTransport
