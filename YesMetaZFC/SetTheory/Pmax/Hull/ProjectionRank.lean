import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSection
import YesMetaZFC.SetTheory.Pmax.Hull.InternalProjection
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 整树与固定实数截面的实际分支回收 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

private def mh_branch_rank_m : Formula 1 3 :=
  .imp (.conj (Formula.isOmega (.bound 0)) (mh_tree_m (.bound 0) (.bound 1) (.bound 2)))
    (.disj (.existsE (mh_path_m (.bound 1) (.bound 2) (.bound 3) .newest))
      (.existsE (.existsE (cg_rank0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))))

private theorem mh_branch_rank_closed_l : mh_branch_rank_m.FreeClosed :=
  ⟨⟨Formula.isOmega_freeClosed _ rfl,mh_tree_m_freeClosed _ _ _ rfl rfl rfl⟩,
    mh_path_m_freeClosed _ _ _ _ rfl rfl rfl rfl,cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩

def mh_branch_rank_s : Sentence := Sentence.forallClosure mh_branch_rank_m mh_branch_rank_closed_l

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

include Z in
private theorem mh_branch_rank_relative_l {K : M.Domain} (tr : M.TransitiveSet K)
    (ne : Nonempty {a : M.Domain // M.mem a K}) (ρ : Env (rt_model_l K ne) 3) :
    let L := rt_model_l K ne
    let w := (ρ.bound 0).val
    let Q := (ρ.bound 1).val
    let T := (ρ.bound 2).val
    Formula.satisfies ρ mh_branch_rank_m ↔
      L.IsOmega (ρ.bound 0) ∧ Mh_tree_d w Q T →
        (∃ q : L.Domain, Mh_path_d w Q T q.val) ∨
          ∃ a R : L.Domain, Cg_rank_d w Q T a.val R.val := by
  let L := rt_model_l K ne
  let w := (ρ.bound 0).val
  let Q := (ρ.bound 1).val
  let T := (ρ.bound 2).val
  have tree : Formula.satisfies ρ (mh_tree_m (.bound 0) (.bound 1) (.bound 2)) ↔ Mh_tree_d w Q T :=
    (rt_model_delta_l tr ne (mh_tree_delta_l ..) ρ).trans (mh_tree_sat_l Z.1 ..)
  have br (q : L.Domain) : Formula.satisfies (ρ.push q)
      (mh_path_m (.bound 1) (.bound 2) (.bound 3) .newest) ↔ Mh_path_d w Q T q.val :=
    (rt_model_delta_l tr ne (mh_path_delta_l ..) (ρ.push q)).trans (mh_path_sat_l Z.1 ..)
  have rr (a R : L.Domain) : Formula.satisfies ((ρ.push a).push R)
      (cg_rank0_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) ↔ Cg_rank_d w Q T a.val R.val :=
    (rt_model_delta_l tr ne (cg_rank0_delta_l ..) ((ρ.push a).push R)).trans (cg_rank0_sat_l kp ..)
  change Formula.satisfies ρ mh_branch_rank_m ↔ _
  simp only [mh_branch_rank_m,Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_exists_iff,Formula.satisfies_isOmega_iff,tree,br,rr]
  rfl

/-- 规范下降秩满到其序数界，因此树有枝或有一份遗传大小受节点集控制的秩。 -/
theorem mh_branch_rank_valid_l (CM : M.Models ZFC) {ω θ K : M.Domain} (hw : M.IsOmega ω)
    (wθ : M.mem ω θ) (lim : M.IsLimitOrdinal θ) (card : M.IsCardinal I θ) (layer : H_d I θ K)
    (ne : Nonempty {x : M.Domain // M.mem x K}) :
    (rt_model_l K ne).SatisfiesSentence mh_branch_rank_s := by
  let L := rt_model_l K ne
  have tr := ZF.h_transitive_l I Z layer
  let w : L.Domain := ⟨ω,ZF.h_ordinal_l I Z lim layer wθ⟩
  have ow := rt_omega_l tr ne Z.1 w hw
  refine (Structure.satisfiesSentence_iff L _).mpr fun f =>
    (Formula.satisfies_forallClosure_iff f mh_branch_rank_m).mpr fun v => ?_
  let ρ : Env L 3 := ⟨v,f⟩
  refine (mh_branch_rank_relative_l Z tr ne ρ).mpr fun ⟨hω,tree⟩ => ?_
  have eq : (ρ.bound 0).val = ω := congrArg Subtype.val ((rt_model_ext_l Z.1 tr ne).eq_of_same_members
    (ρ.bound 0) w (fun x => ⟨hω.2 w ow.1 x,ow.2 (ρ.bound 0) hω.1 x⟩))
  let Q := ρ.bound 1
  let T := ρ.bound 2
  have tree₀ : Mh_tree_d ω Q.val T.val := eq ▸ tree
  have branch_or_rank : (∃ q : L.Domain, Mh_path_d ω Q.val T.val q.val) ∨
      ∃ a R : L.Domain, Cg_rank_d ω Q.val T.val a.val R.val := by
    classical
    obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw Q.val
    by_cases branch : ∃ q, M.IsSetFunctionFromTo I q ω Q.val ∧ Branch_d F T.val q
    · obtain ⟨q,hq⟩ := branch
      have qK := kq_function_hmem_l Z hw lim wθ layer w.property Q.property hq.1
      exact .inl ⟨⟨q,qK⟩,(mh_path_iff_l Z hw space).mpr hq⟩
    · obtain ⟨a,R,rank,onto⟩ := tree_rank_onto_l Z hw (ZFC.dc_l I CM hw) space
        ((mh_tree_iff_l Z hw space).mp tree₀) (fun q fq b => branch ⟨q,fq,b⟩)
      obtain ⟨μ,μθ,dμ⟩ := ZF.hmem_size_l I Z ((layer T.val).mp T.property)
      have fn := fn0_function_l kp rank.function
      obtain ⟨g,gg⟩ := ZF.ordinal_image_bound_l I Z (lim.1.mem μθ) dμ fn onto
      have aθ : M.mem a θ := by
        rcases rank.ordinal.trichotomy Z.1 lim.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp a θ) with e | h | h
        · exact (ZF.cardinal_not_le_member_l I Z card μθ ⟨g,Z.1.eq_of_same_members a θ e ▸ gg⟩).elim
        · exact h
        · obtain ⟨j,hj⟩ := ZF.exists_inclusionInjection Z I (rank.ordinal.transitive.memberSubset h)
          exact (ZF.cardinal_not_le_member_l I Z card μθ (ZF.exists_compositionInjection Z I hj gg)).elim
      have aK := ZF.h_ordinal_l I Z lim layer aθ
      have rK := kq_function_hmem_l Z hw lim wθ layer T.property aK fn
      exact .inr ⟨⟨a,aK⟩,⟨R,rK⟩,rank⟩
  exact eq.symm ▸ branch_or_rank

/-- 母背景的整枝排除内部下降秩，因此工作模型能给出属于自己的某一条真实枝。 -/
theorem mh_branch_rank_capture_l {K c S ω Q F T : M.Domain}
    (src : Smem_d I c K S) (tr : M.TransitiveSet K) (hw : M.IsOmega ω)
    (sat : (smdl_structure_l I (R := S) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wK : M.mem ω K) (qK : M.mem Q K) (tK : M.mem T K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (has : ∃ q, M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q) :
    ∃ q, M.mem q K ∧ M.IsSetFunctionFromTo I q ω Q ∧ Branch_d F T q := by
  let ne : Nonempty {a : M.Domain // M.mem a K} := ⟨⟨ω,wK⟩⟩
  let L := rt_model_l K ne
  let w : L.Domain := ⟨ω,wK⟩
  let ρ : Env L 3 := ⟨fun i => [w,⟨Q,qK⟩,⟨T,tK⟩].get i,fun _ => w⟩
  have all : Formula.satisfies (⟨Fin.elim0,ρ.free⟩ : Env L 0) mh_branch_rank_s.formula :=
    (smem_formula_l I src ne _ ⟨Fin.elim0,ρ.free⟩).mpr ((Structure.satisfiesSentence_iff _ _).mp sat ρ.free)
  have h := (Formula.satisfies_forallClosure_iff ρ.free mh_branch_rank_m).mp all ρ.bound
  rcases (mh_branch_rank_relative_l Z tr ne ρ).mp h
    ⟨rt_omega_l tr ne Z.1 w hw,(mh_tree_iff_l Z hw space).mpr tree⟩ with ⟨r,hr⟩ | ⟨a,R,rk⟩
  · exact ⟨r.val,r.property,(mh_path_iff_l Z hw space).mp hr⟩
  · obtain ⟨q,fq,b⟩ := has
    exact (rk.no_branch_l Z hw space tree fq b).elim

/-- 在同一个工作模型内分离固定实数截面，再用整树二择句回收见证。 -/
theorem mh_projection_rank_capture_l {K c S ω Q F T x : M.Domain}
    (src : Smem_d I c K S) (tr : M.TransitiveSet K) (hw : M.IsOmega ω)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) src.1.2.1))
    (sat : (smdl_structure_l I (R := S) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wK : M.mem ω K) (qK : M.mem Q K) (tK : M.mem T K) (xK : M.mem x K)
    (space : Fseq_space_d I ω Q F) (tree : Tree_d F T)
    (has : Tp_projection_d I ω ω Q F T x) : ∃ q, M.mem q K ∧ Mh_branch_d ω Q T x q := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  obtain ⟨C,hs⟩ := mh_section_exists_l ext sep (⟨ω,wK⟩ : L.Domain) ⟨Q,qK⟩ ⟨T,tK⟩ ⟨x,xK⟩
  let ρ : Env L 5 := ⟨fun i => [⟨ω,wK⟩,⟨Q,qK⟩,⟨T,tK⟩,⟨x,xK⟩,C].get i,fun _ => C⟩
  let η : Env M 5 := image_env_l (Subtype.val : L.Domain → M.Domain) ρ
  have inner := (mh_section_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr hs
  have outer := (smem_delta_image_l I src tr (mh_section_delta_l ..) ρ).mp inner
  have sec : Mh_section_d ω Q T x C.val :=
    (mh_section_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp outer
  obtain ⟨q,h⟩ := has
  have br := (mh_branch_iff_l Z hw space).mpr h
  have treeC := sec.tree_l Z space tree
  obtain ⟨r,rK,fr,brC⟩ := mh_branch_rank_capture_l Z src tr hw sat wK qK C.property space treeC
    ⟨q,h.1,(sec.branch_l Z hw space h.1 br.2.1).mpr br⟩
  exact ⟨r,rK,(sec.branch_l Z hw space fr br.2.1).mp brC⟩

end YesMetaZFC.SetTheory.Pmax
