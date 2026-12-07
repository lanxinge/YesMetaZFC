import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateExistential
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateConstants
import YesMetaZFC.SetTheory.Pmax.Parameter.ProjectionTrace
import YesMetaZFC.SetTheory.Pmax.Hull.CollapsedAlphabet
import YesMetaZFC.Model.SetTheory.Embedding.Theory

/-! # 相邻模板的见证沿同一个实际迭代运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Relative Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 一个模板在地面、初始大模型及迭代模型中的实际树，所有像来自同两张图。 -/
structure Kq_stage_template_d (J : kpair_convention_l.Interpretation M) (ω A B Y l j : M.Domain)
    {n : Nat} (φ : Rt_form_m n) where
  P : M.Domain
  F : M.Domain
  T : M.Domain
  P₀ : M.Domain
  T₀ : M.Domain
  P₁ : M.Domain
  F₁ : M.Domain
  T₁ : M.Domain
  pl : Rd_entry_d P₀ P l
  tl : Rd_entry_d T₀ T l
  pj : Rd_entry_d P₀ P₁ j
  tj : Rd_entry_d T₀ T₁ j
  words : Fseq_space_d J ω P F
  words₁ : Fseq_space_d J ω P₁ F₁
  alphabet : ∃ H, M.mem H Y ∧ M.IsCartesianProduct J P₁ ω H
  tree : Tree_d F₁ T₁
  repr : Kq_template_d J ω A B P F T φ
  same : ∀ x, Tp_projection_d J ω ω P₁ F₁ T₁ x ↔ Tp_projection_d J ω ω P F T x
  capture : ∀ x, M.mem x Y → Tp_projection_d J ω ω P₁ F₁ T₁ x → ∃ f, M.mem f Y ∧ Mh_branch_d ω P₁ T₁ x f

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 扩壳给出的精确投影及两侧分支回收接到同一实际迭代图。 -/
theorem kq_stage_chart_l {n : Nat} {ω A B X c R Y d S j l P F T L T₀ U S₀ C H : M.Domain}
    {φ : Rt_form_m n} (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (wX : M.mem ω X) (lX : M.mem L X) (tX : M.mem T₀ X) (sX : M.mem S₀ X) (cX : M.mem C X)
    (hX : M.mem H X) (pair : M.IsCartesianProduct I L ω H) (tree : Tree_d U T₀)
    (pl : Rd_entry_d L P l) (tl : Rd_entry_d T₀ T l)
    (fp : Fseq_space_d I ω P F) (fl : Fseq_space_d I ω L U)
    (repr : Kq_template_d I ω A B P F T φ)
    (rank : ∃ D α H, M.mem D X ∧ M.mem α X ∧ M.mem H X ∧ Ka_rank_d ω L L T₀ S₀ D α H)
    (origin : ∀ x, Tp_projection_d I ω ω L U T₀ x ↔ Tp_projection_d I ω ω P F T x)
    (cover : ∀ x, M.IsSetFunctionFromTo I x ω ω → Tp_projection_d I ω ω L U T₀ x ∨ Tp_projection_d I ω ω L U S₀ x)
    (capturePos : ∀ x, M.mem x X → Tp_projection_d I ω ω L U T₀ x → ∃ f, M.mem f X ∧ Mh_branch_d ω L T₀ x f)
    (captureNeg : ∀ x, M.mem x X → Tp_projection_d I ω ω L U S₀ x → ∃ f, M.mem f X ∧ Mh_branch_d ω L S₀ x f)
    (trace : ∀ x, M.mem x X → (M.mem x C ↔ Tp_projection_d I ω ω L U T₀ x)) :
    Nonempty (Kq_stage_template_d I ω A B Y l j φ) := by
  have ww := map.omega_l I Z hw trX trY src dst wX
  obtain_dep ⟨P₁,_,pj⟩ := map.1.1.2.2 L lX
  obtain_dep ⟨T₁,_,tj⟩ := map.1.1.2.2 T₀ tX
  obtain_dep ⟨S₁,_,sj⟩ := map.1.1.2.2 S₀ sX
  obtain_dep ⟨C₁,_,cj⟩ := map.1.1.2.2 C cX
  obtain ⟨F₁,fp₁⟩ := ZF.fseq_space_exists_l I Z hw P₁
  obtain_dep ⟨H₁,hY,hj⟩ := map.1.1.2.2 H hX
  have kpY := map.native_models_l Z hw src.1 dst.1 kpX
  have pair' := (mh_product_collapse_l Z hw src dst trX trY map kpX kpY pj ww hj).mp pair
  let ψ : Formula 1 3 := mh_tree_m (.bound 0) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨fun i => [ω,L,T₀].get i,fun _ => ω⟩
  let η : Env M 3 := ⟨fun i => [ω,P₁,T₁].get i,fun _ => ω⟩
  have tr' := smap_delta_l I Z hw trX trY src dst map ψ (mh_tree_m_freeClosed _ _ _ rfl rfl rfl)
    (mh_tree_delta_l ..) ρ η (Fin.cases ww (Fin.cases pj (Fin.cases tj fun i => Fin.elim0 i)))
  have tree' : Tree_d F₁ T₁ := (mh_tree_iff_l Z hw fp₁).mp
    ((mh_tree_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mp
      (tr'.mp ((mh_tree_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr ((mh_tree_iff_l Z hw fl).mpr tree))))
  have all := ka_parameter_move_l Z hw trX trY src dst map ww pj pj tj sj cj fl fl fp₁ fp₁ rank cover capturePos captureNeg trace
  exact ⟨⟨P,F,T,L,T₀,P₁,F₁,T₁,pl,tl,pj,tj,fp,fp₁,⟨H₁,hY,pair'⟩,tree',repr,
    fun x => (all x).1.trans (origin x),fun x => (all x).2.2.2⟩⟩

/-- 原坍塌保留整族树和排斥秩。准备档案重新分离投影并回收新实数的分支，
    同一个大迭代图再给出目标的实际模板。 -/
theorem kq_captured_charts_l {ω A B V P F P₀ F₀ H X₀ X D c R Y d S j l g J : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (kpX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (incl : M.MemberSubset X₀ X) (dX : M.mem D X)
    (wX : M.mem ω X) (pX : M.mem P₀ X₀) (pp : Rd_entry_d P P₀ g)
    (hX : M.mem H X₀) (pair : M.IsCartesianProduct I P₀ ω H)
    (inverse : ∀ x y, Rd_entry_d y x l ↔ Rd_entry_d x y g)
    (fp : Fseq_space_d I ω P F) (fp₀ : Fseq_space_d I ω P₀ F₀)
    (cut : M.IsRestrictionOf I J g V) (fn : M.IsSetFunctionFromTo I J V X₀)
    (templates : ∀ n (φ : Rt_form_m n), ∃ T U, M.mem T V ∧ M.mem U V ∧
      (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω P F T x ↔ ¬ Tp_projection_d I ω ω P F U x)) ∧
      Kq_template_d I ω A B P F T φ)
    (collapse : ∀ T T₀, Rd_entry_d T T₀ J →
      Tree_d F₀ T₀ ∧ (∀ x, Tp_projection_d I ω ω P₀ F₀ T₀ x ↔ Tp_projection_d I ω ω P F T x))
    (ranks : ∀ T U T₀ U₀, Rd_entry_d T T₀ J → Rd_entry_d U U₀ J →
      (∀ x, Tp_projection_d I ω ω P F T x → ¬ Tp_projection_d I ω ω P F U x) →
      ∃ C α H, M.mem C X₀ ∧ M.mem α X₀ ∧ M.mem H X₀ ∧ Ka_rank_d ω P₀ P₀ T₀ U₀ C α H)
    (shared : ∀ x, Fn0_d ω ω x → (M.mem x X ↔ M.mem x D))
    (internal_projection : ∀ P T F, M.mem P X → M.mem T X → Fseq_space_d I ω P F → Tree_d F T →
      ∃ E, M.mem E D ∧ ∀ x,
        (M.mem x E ↔ M.mem x D ∧ Tp_projection_d I ω ω P F T x) ∧
        (M.mem x X → Tp_projection_d I ω ω P F T x → ∃ f, M.mem f X ∧ Mh_branch_d ω P T x f)) :
    ∀ n (φ : Rt_form_m n), Nonempty (Kq_stage_template_d I ω A B Y l j φ) := by
  intro n φ
  obtain_dep ⟨T,U,tV,uV,compl,repr⟩ := templates n φ
  obtain_dep ⟨T₀,tX,tt⟩ := fn.2.2 T tV
  obtain_dep ⟨U₀,uX,uu⟩ := fn.2.2 U uV
  obtain_dep ⟨tree,pos⟩ := collapse T T₀ tt
  obtain_dep ⟨tree',neg⟩ := collapse U U₀ uu
  have no x (t : Tp_projection_d I ω ω P F T x) : ¬ Tp_projection_d I ω ω P F U x :=
    (compl x (fn0_of_function_l kp (t.elim fun _ h => h.2.2.1))).mp t
  obtain_dep ⟨C,α,R₀,cX,aX,rX,rank⟩ := ranks T U T₀ U₀ tt uu no
  have cover x (real : M.IsSetFunctionFromTo I x ω ω) :
      Tp_projection_d I ω ω P₀ F₀ T₀ x ∨ Tp_projection_d I ω ω P₀ F₀ U₀ x := by
    by_cases has : Tp_projection_d I ω ω P F U x
    · exact .inr ((neg x).mpr has)
    · exact .inl ((pos x).mpr ((compl x (fn0_of_function_l kp real)).mpr has))
  obtain_dep ⟨E,eD,positive⟩ := internal_projection P₀ T₀ F₀ (incl _ pX) (incl _ tX) fp₀ tree
  obtain_dep ⟨_,_,negative⟩ := internal_projection P₀ U₀ F₀ (incl _ pX) (incl _ uX) fp₀ tree'
  have localTrace x (hx : M.mem x X) : M.mem x E ↔ Tp_projection_d I ω ω P₀ F₀ T₀ x :=
    (positive x).1.trans ⟨And.right,fun hit =>
      ⟨(shared x (hit.elim fun _ h => fn0_of_function_l kp h.2.2.1)).mp hx,hit⟩⟩
  exact kq_stage_chart_l Z hw trX trY src dst map kpX wX (incl _ pX) (incl _ tX) (incl _ uX) (trX D dX E eD)
    (incl _ hX) pair tree ((inverse P P₀).mpr pp) ((inverse T T₀).mpr ((cut.2 T T₀).mp tt).2)
    fp fp₀ repr ⟨C,α,R₀,incl _ cX,incl _ aX,incl _ rX,rank⟩ pos cover
    (fun x => (positive x).2) (fun x => (negative x).2) localTrace

/-- 源遗传片段验证见证句，初始坍塌反射它，迭代再将它送至真实目标。 -/
theorem kq_stage_witness_l {n : Nat} {ω θ K d S X c R Y e U l j A B C C' L J : M.Domain} {φ : Rt_form_m (n+1)}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (ba : Baire_d I ω B)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y) (top : Smem_d I d K S)
    (src : Smem_d I c X R) (dst : Smem_d I e Y U)
    (inverse : Smap_d I ω c d X K l) (iterate : Smap_d I ω c e X Y j)
    (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (cb : Rd_entry_d C B l) (cc : Rd_entry_d C C' j)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k)
    (parent : Kq_stage_template_d I ω A B Y l j (.existsR φ))
    (child : Kq_stage_template_d I ω A B Y l j φ)
    (v : Fin n → M.Domain) (vY : ∀ i, M.mem (v i) Y) (vB : ∀ i, M.mem (v i) B) :
    Rt_truth_d A B (.existsR φ) v → ∃ y, M.mem y Y ∧ M.mem y B ∧ Rt_truth_d A B φ (Fin.cases y v) := by
  have trK := ZF.h_transitive_l I Z hK
  have wwl := inverse.omega_l I Z hw trX trK src top wX
  have wwj := iterate.omega_l I Z hw trX trY src dst wX
  have ⟨ll,jl⟩ := kq_pair_fixed_l Z hw trX trK src top inverse wX lX jX prod fn
  have ⟨lj,jj⟩ := kq_pair_fixed_l Z hw trX trY src dst iterate wX lX jX prod fn
  have natl := inverse.natural_l Z hw trX trK src top wX
  have natj := iterate.natural_l Z hw trX trY src dst wX
  obtain_dep ⟨o,zero,ow⟩ := hw.1.1
  obtain_dep ⟨a,na⟩ := num_exists_l kp n
  have aw := num_mem_l Z.1 hw na
  obtain_dep ⟨b,ab,bw⟩ := hw.1.2 a aw
  let v₀ : Fin 11 → M.Domain := fun i => [ω,C,L,J,o,a,b,parent.P₀,child.P₀,parent.T₀,child.T₀].get i
  let vK : Fin 11 → M.Domain := fun i => [ω,B,L,J,o,a,b,parent.P,child.P,parent.T,child.T].get i
  let vY' : Fin 11 → M.Domain := fun i => [ω,C',L,J,o,a,b,parent.P₁,child.P₁,parent.T₁,child.T₁].get i
  have anchors : ∀ i, Rd_entry_d (v₀ i) (vK i) l :=
    Fin.cases wwl (Fin.cases cb (Fin.cases ll (Fin.cases jl (Fin.cases (natl o ow) (Fin.cases (natl a aw)
      (Fin.cases (natl b bw) (Fin.cases parent.pl (Fin.cases child.pl (Fin.cases parent.tl
        (Fin.cases child.tl (fun i => Fin.elim0 i)))))))))))
  have moved : ∀ i, Rd_entry_d (v₀ i) (vY' i) j :=
    Fin.cases wwj (Fin.cases cc (Fin.cases lj (Fin.cases jj (Fin.cases (natj o ow) (Fin.cases (natj a aw)
      (Fin.cases (natj b bw) (Fin.cases parent.pj (Fin.cases child.pj (Fin.cases parent.tj
        (Fin.cases child.tj (fun i => Fin.elim0 i)))))))))))
  have hk : Kq_witness_d K vK := kq_witness_hmem_l Z hw lim wθ hK (inverse.1.1.output_mem_of_pairMember cb)
    (inverse.1.1.output_mem_of_pairMember child.tl) ba zero na ab table parent.words child.words parent.repr child.repr
  have hx := (kq_witness_move_l Z hw trX trK src top inverse anchors).mpr hk
  have hy := (kq_witness_move_l Z hw trX trY src dst iterate moved).mp hx
  have realsK x (_ : M.mem x K) := (ba.2 x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have realsX := (kq_reals_move_l Z hw trX trK src top inverse wwl cb).mpr realsK
  have realsY := (kq_reals_move_l Z hw trX trY src dst iterate wwj cc).mp realsX
  have ky := iterate.native_models_l Z hw src.1 dst.1 kx
  exact kq_witness_recover_l Z hw dst trY ky (iterate.1.1.output_mem_of_pairMember cc) ba realsY zero na table
    parent.repr child.repr parent.same child.same parent.capture child.words₁ hy v vY vB

/-- 准备后原生理论沿实际迭代图传递。在目标只沿子模板的前缀拉回树寻找绑定值。 -/
theorem kq_stage_witness_prepared_l
    {ω X c R Y d S j l A B C C' L J : M.Domain} {n : Nat} {φ : Rt_form_m (n + 1)}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (ba : Baire_d I ω B)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (iterate : Smap_d I ω c d X Y j)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X) (cc : Rd_entry_d C C' j)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i k x, Kq_pair_d L J i k x ↔ M.mem i ω ∧ M.mem k ω ∧ Oc_pair_d I i k x)
    (reals : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x))
    (child : Kq_stage_template_d I ω A B Y l j φ)
    (v : Fin n → M.Domain) (vY : ∀ i, M.mem (v i) Y) (vB : ∀ i, M.mem (v i) B) :
    Rt_truth_d A B (.existsR φ) v → ∃ y, M.mem y Y ∧ M.mem y B ∧ Rt_truth_d A B φ (Fin.cases y v) := by
  let Φ : Theory := fun s => Il_source_axiom_d s ∨ s = mh_branch_rank_s
  have both : (smdl_structure_l I (R := R) src.1.2.1).Models Φ :=
    ⟨theory.1,fun s h => h.elim (theory.2 s) (fun e => e.symm ▸ rank)⟩
  have target := iterate.native_models_l Z hw src.1 dst.1 both
  have theoryY : (smdl_structure_l I (R := S) dst.1.2.1).Models Il_source_axiom_d :=
    ⟨target.1,fun s h => target.2 s (.inl h)⟩
  have ww := iterate.omega_l I Z hw trX trY src dst wX
  have ⟨ll,jj⟩ := kq_pair_fixed_l Z hw trX trY src dst iterate wX lX jX prod fn
  obtain_dep ⟨P,pY,alphabet⟩ := child.alphabet
  exact kq_witness_native_l Z dst trY wf hw theoryY (target.2 _ (.inr rfl))
    (iterate.1.1.output_mem_of_pairMember ww) (iterate.1.1.output_mem_of_pairMember cc)
    (iterate.1.1.output_mem_of_pairMember ll) (iterate.1.1.output_mem_of_pairMember jj)
    pY (iterate.1.1.output_mem_of_pairMember child.pj) (iterate.1.1.output_mem_of_pairMember child.tj)
    prod table alphabet child.words₁ child.tree ba ((kq_reals_move_l Z hw trX trY src dst iterate ww cc).mp reals)
    child.repr child.same v vY vB

end YesMetaZFC.SetTheory.Pmax
