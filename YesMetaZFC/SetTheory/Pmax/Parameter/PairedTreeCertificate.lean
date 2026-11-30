import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeRank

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
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 从两条争夺同一实数的分支取实际同步前缀图，其秩值构成实际序数下降列。 -/
theorem Ka_rank_d.no_overlap_l {ω P Q F G T U D α H x : M.Domain}
    (rank : Ka_rank_d ω P Q T U D α H) (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G)
    (pos : Tp_projection_d I ω ω P F T x) : ¬ Tp_projection_d I ω ω Q G U x := by
  rintro ⟨g,fg,bg,xg⟩
  obtain ⟨f,ff,bf,xf⟩ := pos
  let ρ : Env M 6 := ⟨fun i => [P,Q,T,U,f,g].get i,fun _ => ω⟩
  let φ : BinarySchema 6 := {
    code := closedₛ ka_branch_node_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  have sat n p : φ.denote ρ n p ↔ Ka_branch_node_d P Q T U f g n p := readₛ ka_branch_node_sat_l Z.1 ..
  obtain ⟨J,fj,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := D)
    (fun n nw => by
      obtain ⟨s,st,rs⟩ := (tree_branch_l I Z hw space ff).mp bf n nw
      obtain ⟨t,tu,rt⟩ := (tree_branch_l I Z hw space' fg).mp bg n nw
      have fs := rs.isSetFunctionFromTo ff (hw.transitive kp n nw)
      have ft := rt.isSetFunctionFromTo fg (hw.transitive kp n nw)
      have sf := (ds_restrict_iff_l I fs ff.1).mp rs
      have tg := (ds_restrict_iff_l I ft fg.1).mp rt
      obtain ⟨p,_,pq⟩ := rank.2.2.1 s st t tu n nw (ka_branch_prefix_l Z fs ft sf tg ff fg xf xg)
      exact ⟨p,(sat n p).mpr ⟨s,st,t,tu,pq,fn0_of_function_l kp fs,fn0_of_function_l kp ft,sf,tg⟩⟩)
    (fun n _ p q np nq => by
      obtain ⟨s,_,t,_,pq,fs,ft,sf,tg⟩ := (sat n p).mp np
      obtain ⟨v,_,w,_,qr,fv,fw,vf,wg⟩ := (sat n q).mp nq
      have sv := ((ds_restrict_iff_l I (fn0_function_l kp fs) ff.1).mpr sf).eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fv) ff.1).mpr vf)
      have tw := ((ds_restrict_iff_l I (fn0_function_l kp ft) fg.1).mpr tg).eq Z.1
        ((ds_restrict_iff_l I (fn0_function_l kp fw) fg.1).mpr wg)
      exact kpair_unique_l M Z.1 (sv ▸ tw ▸ pq) qr)
    (fun n p nw np => by
      obtain ⟨s,st,t,tu,pair,fs,ft,sf,tg⟩ := (sat n p).mp np
      obtain ⟨q,qd,code⟩ := rank.2.2.1 s st t tu n nw
        (ka_branch_prefix_l Z (fn0_function_l kp fs) (fn0_function_l kp ft) sf tg ff fg xf xg)
      exact kpair_unique_l M Z.1 code pair ▸ qd)
  obtain ⟨R,fr,comp⟩ := ZF.fseq_compose_l I Z (fn0_function_l kp rank.2.1) fj
  obtain ⟨E,wf,edges⟩ := wf_membership_l Z α
  apply wf_no_desc_l Z hw wf (fn0_of_function_l kp fr)
  intro i j a b ij ia jb
  obtain ⟨p,ip,pa⟩ := (comp.2 i a).mp ia
  obtain ⟨q,jq,qb⟩ := (comp.2 j b).mp jb
  obtain ⟨s,st,t,tu,pair,fs,ft,sf,tg⟩ := (sat i p).mp ((read i p).mp ip).2
  obtain ⟨v,vt,w,wu,code,fv,fw,vf,wg⟩ := (sat j q).mp ((read j q).mp jq).2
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
