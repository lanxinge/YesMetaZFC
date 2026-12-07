import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters

/-! # 同步乘积树的地面秩与投影的持久不交 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

-- 同步字母是原两个字母的有序对，两者在实数坐标的实际值相同。
private noncomputable def tp_sync_d (C d e l r B : M.Domain) : Prop := ∀ w, M.mem w B ↔ M.mem w C ∧
  ∃ p q a, Rd_entry_d w p d ∧ Rd_entry_d w q e ∧ Rd_entry_d p a l ∧ Rd_entry_d q a r

include z in
private theorem tp_sync_l (C d e l r : M.Domain) : ∃ B, tp_sync_d C d e l r B := by
  let ρ : Env M 4 := ⟨fun i => [d,e,l,r].get i,fun _ => C⟩
  let φ : UnarySchema 4 := { code := closedₛ set[5] ⟪∃ p q a,
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 5)⌝ₛ,p,⌜(.bound 1 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 5)⌝ₛ,q,⌜(.bound 2 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(p,a,⌜(.bound 3 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(q,a,⌜(.bound 4 : Term 5)⌝ₛ)⟫ }
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d z φ ρ C
  refine ⟨B,fun w => (sep w).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
  rfl

private theorem tp_sync_branch_l {ω A Y Z C B d e l r d' e' F K L T S U V D : M.Domain}
    (hw : M.IsOmega ω) (prod : M.IsCartesianProduct I C Y Z)
    (fd : M.IsSetFunctionFromTo I d C Y) (fe : M.IsSetFunctionFromTo I e C Z)
    (read : ∀ w p q, M.mem w C → KPair_d M w p q → Rd_entry_d w p d ∧ Rd_entry_d w q e)
    (left : Tp_left_d I Y A l) (right : Tp_left_d I Z A r) (sync : tp_sync_d C d e l r B)
    (space : Fseq_space_d I ω B F) (sy : Fseq_space_d I ω Y K) (sz : Fseq_space_d I ω Z L)
    (dr : M.IsRestrictionOf I d' d B) (er : M.IsRestrictionOf I e' e B)
    (pu : Tr_pull_d I d' F T U) (pv : Tr_pull_d I e' F S V)
    (inter : ∀ w, M.mem w D ↔ M.mem w U ∧ M.mem w V) :
    (∃ w, M.IsSetFunctionFromTo I w ω B ∧ Branch_d F D w) ↔
      ∃ x, Tp_projection_d I ω A Y K T x ∧ Tp_projection_d I ω A Z L S x := by
  have sub : M.MemberSubset B C := fun w hw => ((sync w).mp hw).1
  have fd' := dr.isSetFunctionFromTo fd sub
  have fe' := er.isSetFunctionFromTo fe sub
  have recode {d t w p : M.Domain} (cut : M.IsRestrictionOf I t d B)
      (fw : M.IsSetFunctionFromTo I w ω B) : Fseq_recode_d I t w p ↔ Fseq_recode_d I d w p := by
    have read i a : (∃ u, Rd_entry_d i u w ∧ Rd_entry_d u a t) ↔
        ∃ u, Rd_entry_d i u w ∧ Rd_entry_d u a d :=
      ⟨fun ⟨u,iu,ua⟩ => ⟨u,iu,((cut.2 u a).mp ua).2⟩,
        fun ⟨u,iu,ua⟩ => ⟨u,iu,(cut.2 u a).mpr ⟨fw.output_mem_of_pairMember iu,ua⟩⟩⟩
    exact ⟨fun h => ⟨h.1,fun i a => (h.2 i a).trans (read i a)⟩,
      fun h => ⟨h.1,fun i a => (h.2 i a).trans (read i a).symm⟩⟩
  constructor
  · rintro ⟨w,fw,bw⟩
    obtain_dep ⟨p,fp,wp'⟩ := ZF.fseq_compose_l I z fd' fw
    obtain_dep ⟨q,fq,wq'⟩ := ZF.fseq_compose_l I z fe' fw
    have wp := (recode dr fw).mp wp'
    have wq := (recode er fw).mp wq'
    obtain_dep ⟨x,fx,px⟩ := ZF.fseq_compose_l I z left.1 fp
    obtain_dep ⟨y,fy,qy⟩ := ZF.fseq_compose_l I z right.1 fq
    have eq : y = x := by
      apply Classical.byContradiction
      intro ne
      obtain_dep ⟨i,a,b,hi,ia,ib,ab⟩ := ds_differ_l I z.1 fy fx ne
      obtain_dep ⟨u,hu,iu⟩ := fw.2.2 i hi
      obtain_dep ⟨_,p',q',c,up,uq,pc,qc⟩ := (sync u).mp hu
      have cy := (qy.2 i c).mpr ⟨q',(wq.2 i q').mpr ⟨u,iu,uq⟩,qc⟩
      have cx := (px.2 i c).mpr ⟨p',(wp.2 i p').mpr ⟨u,iu,up⟩,pc⟩
      exact ab ((fy.1.2 i a c ia cy).trans (fx.1.2 i b c ib cx).symm)
    subst y
    have branches := (tree_inter_branch_l inter).mp bw
    refine ⟨x,⟨p,fp,?_,(left.projection_l I z fp).mp px⟩,⟨q,fq,?_,(right.projection_l I z fq).mp qy⟩⟩
    · exact (pu.branch_l I z hw fd' space sy fw wp').mp branches.1
    · exact (pv.branch_l I z hw fe' space sz fw wq').mp branches.2
  · rintro ⟨x,⟨p,fp,bp,px⟩,⟨q,fq,bq,qx⟩⟩
    have fx := px.1
    have px := (left.projection_l I z fp).mpr px
    have qx := (right.projection_l I z fq).mpr qx
    obtain_dep ⟨w,fw,wp,wq⟩ := cl_pair_word_l z prod fd fe read
      (fn0_of_function_l (ZF.modelsKP z) fp) (fn0_of_function_l (ZF.modelsKP z) fq)
    have fwB : M.IsSetFunctionFromTo I w ω B := ⟨fw.1,fw.2.1,fun i hi => by
      obtain_dep ⟨u,hu,iu⟩ := fw.2.2 i hi
      obtain_dep ⟨p',_,q',_,pair⟩ := (prod u).mp hu
      have ⟨up,uq⟩ := read u p' q' hu pair
      obtain_dep ⟨a,_,pa⟩ := left.1.2.2 p' (fd.output_mem_of_pairMember up)
      obtain_dep ⟨b,_,qb⟩ := right.1.2.2 q' (fe.output_mem_of_pairMember uq)
      have ia := (px.2 i a).mpr ⟨p',(wp.2 i p').mpr ⟨u,iu,up⟩,pa⟩
      have ib := (qx.2 i b).mpr ⟨q',(wq.2 i q').mpr ⟨u,iu,uq⟩,qb⟩
      exact ⟨u,(sync u).mpr ⟨hu,p',q',a,up,uq,pa,(fx.1.2 i a b ia ib).symm ▸ qb⟩,iu⟩⟩
    exact ⟨w,fwB,(tree_inter_branch_l inter).mpr
      ⟨(pu.branch_l I z hw fd' space sy fwB ((recode dr fwB).mpr wp)).mpr bp,
        (pv.branch_l I z hw fe' space sz fwB ((recode er fwB).mpr wq)).mpr bq⟩⟩

/-- 地面的共同分支树取得实际序数秩。任何保持旧集合成员和 ω 的外模型中，
    新的实数也不能同时进入两个原投影。 -/
theorem tp_disjoint_image_l {N : Structure.{v}} (ZN : N.Models ZF)
    (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    {ω A Γ Λ Y Z K L T S : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (j ω)) (dc : Dc_d I ω)
    (pair : M.IsCartesianProduct I Y A Γ) (pair' : M.IsCartesianProduct I Z A Λ)
    (sy : Fseq_space_d I ω Y K) (sz : Fseq_space_d I ω Z L) (tree : Tree_d K T) (tree' : Tree_d L S)
    (disjoint : ∀ x, Tp_projection_d I ω A Y K T x → ¬ Tp_projection_d I ω A Z L S x) :
    ∀ x, Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j ω) (j A) (j Y) (j K) (j T) x →
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (j ω) (j A) (j Z) (j L) (j S) x := by
  obtain_dep ⟨C,prod⟩ := ZF.exists_cartesianProduct z I Y Z
  obtain_dep ⟨d,e,fd,fe,read⟩ := cl_pair_maps_l z prod
  obtain_dep ⟨l,left⟩ := tp_left_l I z pair
  obtain_dep ⟨r,right⟩ := tp_left_l I z pair'
  obtain_dep ⟨B,sync⟩ := tp_sync_l z C d e l r
  have sub : M.MemberSubset B C := fun a ha => ((sync a).mp ha).1
  obtain_dep ⟨d',dr⟩ := ZF.exists_restriction z I d B
  obtain_dep ⟨e',er⟩ := ZF.exists_restriction z I e B
  have fd' := dr.isSetFunctionFromTo fd sub
  have fe' := er.isSetFunctionFromTo fe sub
  obtain_dep ⟨F,space⟩ := ZF.fseq_space_exists_l I z hw B
  obtain_dep ⟨U,pu⟩ := tr_pull_exists_l I z d' F T
  obtain_dep ⟨V,pv⟩ := tr_pull_exists_l I z e' F S
  obtain_dep ⟨D,inter⟩ := tree_inter_exists_l z U V
  have dt := tree_inter_l (pu.tree_l I z fd' space sy tree) (pv.tree_l I z fe' space sz tree') inter
  have no w (fw : M.IsSetFunctionFromTo I w ω B) : ¬ Branch_d F D w := by
    intro bw
    obtain_dep ⟨x,hx,hx'⟩ := (tp_sync_branch_l z hw prod fd fe read left right sync space sy sz dr er pu pv inter).mp ⟨w,fw,bw⟩
    exact disjoint x hx hx'
  obtain_dep ⟨α,H,rank⟩ := tree_rank_l z hw dc space dt no
  let J := kp_pair_l (ZF.modelsKP ZN)
  have mem {a b : M.Domain} := image_member_l j ji jf (a := a) (b := b)
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP z)) ZN.1
  have prod' : N.IsCartesianProduct J (j C) (j Y) (j Z) := image_product_l j ji jf prod
  have f {a b c : M.Domain} (h : M.IsSetFunctionFromTo I a b c) : N.IsSetFunctionFromTo J (j a) (j b) (j c) :=
    image_function_l j ji jf h
  have read' w p q (hw : N.mem w (j C)) (h : KPair_d N w p q) :
      Rd_entry_d w p (j d) ∧ Rd_entry_d w q (j e) := by
    obtain ⟨w₀,hw₀,rfl⟩ := (jf C w).mp hw
    obtain_dep ⟨p₀,_,q₀,_,hpq⟩ := (prod w₀).mp hw₀
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N (image_kpair_l j jf hpq) h
    exact ⟨(ent _ _ _).mp (read w₀ p₀ q₀ hw₀ hpq).1,(ent _ _ _).mp (read w₀ p₀ q₀ hw₀ hpq).2⟩
  have sync' : tp_sync_d (j C) (j d) (j e) (j l) (j r) (j B) := by
    intro w
    constructor
    · intro hw
      obtain ⟨w₀,hw₀,rfl⟩ := (jf B w).mp hw
      obtain_dep ⟨hc,p,q,a,hp,hq,ha,hb⟩ := (sync w₀).mp hw₀
      exact_pack ⟨mem.mpr hc,j p,j q,j a,(ent _ _ _).mp hp,(ent _ _ _).mp hq,(ent _ _ _).mp ha,(ent _ _ _).mp hb⟩
    · rintro ⟨hw,p,q,a,hp,hq,ha,hb⟩
      obtain ⟨w₀,hw₀,rfl⟩ := (jf C w).mp hw
      obtain ⟨p₀,_,rfl⟩ := (jf Y p).mp ((f fd).output_mem_of_pairMember hp)
      obtain ⟨q₀,_,rfl⟩ := (jf Z q).mp ((f fe).output_mem_of_pairMember hq)
      obtain ⟨a₀,_,rfl⟩ := (jf A a).mp ((f left.1).output_mem_of_pairMember ha)
      exact mem.mpr ((sync w₀).mpr ⟨hw₀,p₀,q₀,a₀,(ent _ _ _).mpr hp,(ent _ _ _).mpr hq,
        (ent _ _ _).mpr ha,(ent _ _ _).mpr hb⟩)
  have inter' w : N.mem w (j D) ↔ N.mem w (j U) ∧ N.mem w (j V) := by
    constructor
    · intro hw
      obtain ⟨a,ha,rfl⟩ := (jf D w).mp hw
      exact ⟨mem.mpr ((inter a).mp ha).1,mem.mpr ((inter a).mp ha).2⟩
    · rintro ⟨hw,hv⟩
      obtain ⟨a,ha,rfl⟩ := (jf U w).mp hw
      exact mem.mpr ((inter a).mpr ⟨ha,mem.mp hv⟩)
  have s' {X F : M.Domain} (s : Fseq_space_d I ω X F) := image_fseq_l z ZN j ji jf hw hw' s
  have space' := s' space
  have criterion := tp_sync_branch_l ZN hw' prod' (f fd) (f fe) read'
    (left.image_l z ZN j ji jf) (right.image_l z ZN j ji jf) sync' space' (s' sy) (s' sz)
    (image_restriction_l z ZN j ji jf fd.1.1 dr) (image_restriction_l z ZN j ji jf fe.1.1 er)
    (image_tree_pullback_l z ZN j ji jf fd' space pu) (image_tree_pullback_l z ZN j ji jf fe' space pv) inter'
  intro x hx hx'
  obtain_dep ⟨w,fw,bw⟩ := criterion.mpr ⟨x,hx,hx'⟩
  exact (image_tree_rank_l z ZN j ji jf rank).no_branch_l ZN hw' space' (image_tree_l j ji jf dt) fw bw

end YesMetaZFC.SetTheory.LargeCardinal
