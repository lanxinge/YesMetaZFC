import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixSchedule
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! # 共尾代表表的有限树节点检验 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate It_prefix_digit_d / it_prefix_digit_m (s i a) in M using Z.1 :=
  ⟪∃ p ∈ s, ∃ r ∈ p, ∃ v ∈ r,
    kpair0_sat_l(p,i,v) ∧ (∃ t ∈ v, ∃ b ∈ t, kpair0_sat_l(v,a,b))⟫

theorem it_prefix_digit_delta_l {n} (s i a : Term n) : (it_prefix_digit_m s i a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))))

theorem it_prefix_digit_iff_l {s i a : M.Domain} :
    It_prefix_digit_d s i a ↔ ∃ v b, Rd_entry_d i v s ∧ KPair_d M v a b := by
  refine ⟨fun ⟨p,hp,r,_,v,_,iv,t,_,b,_,code⟩ => ⟨v,b,⟨p,iv,hp⟩,code⟩,?_⟩
  rintro ⟨v,b,⟨p,iv,hp⟩,code⟩
  obtain ⟨r,hr,vr⟩ := (kpair_union_l M iv v).mpr (.inr rfl)
  obtain ⟨t,ht,bt⟩ := (kpair_union_l M code b).mpr (.inr rfl)
  exact ⟨p,hp,r,hr,v,vr,iv,t,ht,b,bt,code⟩

/-- 有限节点只检查所属阶段、原树成员、长度及实数坐标。 -/
def It_prefix_test_d (ω o Q G B A₀ S₀ x n u : M.Domain) : Prop :=
    ∃ i v m a X R w z k Aᵢ Sᵢ j, KPair_d M u i v ∧ M.mem i B ∧ M.mem n i ∧ M.SuccessorOf m n ∧
      Rd_entry_d i a Q ∧ Smdl_d I a X R ∧ Rr_layer_d I ω X R w z ∧ Rd_entry_d m k z ∧
      It_map_d G o i j ∧ Rd_entry_d A₀ Aᵢ j ∧ Rd_entry_d S₀ Sᵢ j ∧ Rd_entry_d v Sᵢ R ∧
      Rr_truth_d I X R (fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (fun l => [k,Aᵢ,v].get l) ∧
      ∀ l a l' a', M.mem l m → Rd_entry_d l a x → Rd_entry_d l l' z → Rd_entry_d a a' z →
        Rr_truth_d I X R (it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (fun p => [v,l',a'].get p)

/-- 一行的树成员、长度和实数坐标，由有限节点的原关系解释读取。 -/
theorem It_prefix_schedule_d.row_truth_l {ω o c T Q G E B d N W P C L q A S A₀ S₀ e x n u : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (fq : M.IsSetFunctionFromTo I q ω A) (proj : M.IsLeftFunctionProjection I x q ω ω)
    (table : It_prefix_schedule_d Z ω B P q S C L) (row : Rd_entry_d n u L) :
    It_prefix_test_d Z ω o Q G B A₀ S₀ x n u := by
  let hw := tree.omega
  obtain ⟨i,v,m,s,g,uv,ib,ni,su,hs,rs,ig,vs⟩ := table.owner n u row
  obtain ⟨a,ha⟩ := (tree.diagram.model_domain i).mp (branch.subset i ib)
  obtain ⟨X,R,w,K,z,src,core,numbers⟩ := (tree.sources i a ha).objects
  have leg := cone.elementary i g a X R ig ha src
  have num := numbers.omega_image_mem_l I Z hw core.ext src dst tr leg
  obtain ⟨j,hj⟩ := tree.diagram.map_l Z (tree.diagram.order.root_l Z empty i (branch.subset i ib))
  have cmp := cone.toIt_embedding_d.comp_l Z tree.diagram branch.subset hj root ig
  obtain ⟨Aᵢ,jA,gA⟩ := (cmp.2 A₀ A).mp ea
  obtain ⟨Sᵢ,jS,gS⟩ := (cmp.2 S₀ S).mp es
  have mw : M.mem m ω := by
    obtain ⟨k,hk,kw⟩ := hw.1.2 n (table.function.input_mem_of_pairMember row)
    exact (hk.eq Z.1 su) ▸ kw
  obtain ⟨k,_,mk⟩ := numbers.injection.1.2.2 m mw
  have mem := (leg.relation_l I Z hw src dst.1 vs gS).mpr
    ((dst.2 s S).mpr ⟨leg.1.1.output_mem_of_pairMember vs,leg.1.1.output_mem_of_pairMember gS,hs⟩)
  refine ⟨i,v,m,a,X,R,w,z,k,Aᵢ,Sᵢ,j,uv,ib,ni,su,ha,src,numbers,mk,hj,jA,jS,mem,?_,?_⟩
  · let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    have before : Fn0_d m A s := fn0_of_function_l (ZF.modelsKP Z) (rs.isSetFunctionFromTo fq
      (hw.transitive (ZF.modelsKP Z) m mw))
    have good := (rr_truth_mem_l I tr dst φ (fn0_delta_l ..) (fun l => [m,A,s].get l)).mpr
      ⟨Fin.cases (leg.1.1.output_mem_of_pairMember (num.2 m k mk)) (Fin.cases
        (leg.1.1.output_mem_of_pairMember gA) (Fin.cases (leg.1.1.output_mem_of_pairMember vs) (fun i => Fin.elim0 i))),
        (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr before⟩
    exact good.pull_l I Z hw src dst.1 leg (fn0_m_freeClosed _ _ _ rfl rfl rfl)
      (Fin.cases (num.2 m k mk) (Fin.cases gA (Fin.cases vs (fun i => Fin.elim0 i))))
  · intro l a l' a' lm la ll aa
    let φ := it_prefix_digit_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    obtain ⟨y,b,ly,ab⟩ := (proj.2 l a).mp la
    have before := (it_prefix_digit_iff_l (s := s) (i := l) (a := a)).mpr ⟨y,b,(rs.2 l y).mpr ⟨lm,ly⟩,ab⟩
    have xl := num.2 l l' ll
    have xa := num.2 a a' aa
    have good := (rr_truth_mem_l I tr dst φ (it_prefix_digit_delta_l ..) (fun p => [s,l,a].get p)).mpr
      ⟨Fin.cases (leg.1.1.output_mem_of_pairMember vs) (Fin.cases
        (leg.1.1.output_mem_of_pairMember xl) (Fin.cases (leg.1.1.output_mem_of_pairMember xa) (fun i => Fin.elim0 i))),
        (it_prefix_digit_sat_l Z _ (.bound 0) (.bound 1) (.bound 2)).mpr before⟩
    exact good.pull_l I Z hw src dst.1 leg (it_prefix_digit_m_freeClosed _ _ _ rfl rfl rfl)
      (Fin.cases vs (Fin.cases xl (Fin.cases xa (fun i => Fin.elim0 i))))

def It_prefix_link_d (Q G u v : M.Domain) : Prop :=
    ∃ i j a b f t c X R, KPair_d M u i a ∧ KPair_d M v j b ∧ M.mem i j ∧
      It_map_d G i j f ∧ Rd_entry_d a t f ∧ Rd_entry_d j c Q ∧ Smdl_d I c X R ∧
      Rr_truth_d I X R (Formula.subset (.bound 0 : Term 2) (.bound 1)) (fun k => [t,b].get k)

/-- 两行按原树的实际边比较。较早代表的像在较晚模型中是较晚代表的初段。 -/
theorem It_prefix_schedule_d.compatible_l {ω T Q G B d N W P C L q A S n m u v : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω ω T Q G) (branch : It_branch_d ω T B)
    (cone : It_cone_d I ω B Q G d N W P) (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (fq : M.IsSetFunctionFromTo I q ω A) (table : It_prefix_schedule_d Z ω B P q S C L)
    (nm : M.mem n m) (nu : Rd_entry_d n u L) (mv : Rd_entry_d m v L) : It_prefix_link_d Z Q G u v := by
  obtain ⟨i,a,k,s,g,ua,ib,_,su,_,rs,ig,as⟩ := table.owner n u nu
  obtain ⟨j,b,l,s',g',vb,jb,_,sv,_,rt,jg,bt⟩ := table.owner m v mv
  have ij := table.increasing n m u v i j a b nm nu mv ua vb
  obtain ⟨f,hf⟩ := diagram.map_l Z (branch.forward_l diagram.order ib jb (.inr ij))
  obtain ⟨t,at',ts⟩ := ((cone.toIt_embedding_d.comp_l Z diagram branch.subset hf ig jg).2 a s).mp as
  obtain ⟨c,X,R,jc,mdl⟩ := diagram.model_l Z (branch.subset j jb)
  have leg := cone.elementary j g' c X R jg jc mdl
  have wn := table.function.input_mem_of_pairMember nu
  have wm := table.function.input_mem_of_pairMember mv
  have wk : M.mem k ω := by
    obtain ⟨k',hk,hkw⟩ := hw.1.2 n wn
    exact hk.eq Z.1 su ▸ hkw
  have kl : M.MemberSubset k l := fun h hh => (sv h).mpr (.inl (((su h).mp hh).elim
    (fun hn => (diagram.order.ordinal.mem wm).transitive n nm h hn)
    (fun he => Z.1.eq_of_same_members h n he ▸ nm)))
  have sub : M.MemberSubset s s' := by
    intro p hp
    have fs := rs.isSetFunctionFromTo fq (hw.transitive (ZF.modelsKP Z) k wk)
    obtain ⟨h,w,pair⟩ := fs.1.1 p hp
    obtain ⟨hk,hq⟩ := (rs.2 h w).mp ⟨p,pair,hp⟩
    obtain ⟨p',pair',hp'⟩ := (rt.2 h w).mpr ⟨kl h hk,hq⟩
    exact kpair_unique_l M Z.1 pair' pair ▸ hp'
  let φ := Formula.subset (.bound 0 : Term 2) (.bound 1)
  have truth := (rr_truth_mem_l I tr dst φ (.atom _ _ _) (fun k => [s,s'].get k)).mpr
    ⟨Fin.cases (leg.1.1.output_mem_of_pairMember ts) (Fin.cases (leg.1.1.output_mem_of_pairMember bt)
      (fun i => Fin.elim0 i)),(Formula.satisfies_subset_iff ..).mpr sub⟩
  exact ⟨i,j,a,b,f,t,c,X,R,ua,vb,ij,hf,at',jc,mdl,
    truth.pull_l I Z hw mdl dst.1 leg (by simp -implicitDefEqProofs [φ])
      (Fin.cases ts (Fin.cases bt (fun i => Fin.elim0 i)))⟩

/-- 共尾标记及当前模型代表的完整有限检验。 -/
structure It_prefix_tests_d (ω o Q G B A₀ S₀ x C L : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I L ω C
  row : ∀ n u, Rd_entry_d n u L → It_prefix_test_d Z ω o Q G B A₀ S₀ x n u
  link : ∀ n m u v, M.mem n m → Rd_entry_d n u L → Rd_entry_d m v L → It_prefix_link_d Z Q G u v

/-- 投影枝产生同一共尾枝上可用原阶段模型逐行检验的实际代表序列。 -/
theorem Tp_projection_d.prefix_tests_l (CM : M.Models ZFC) {ω o c T Q G E B d N W P A F S A₀ S₀ e x : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E) (empty : ∀ x, ¬ M.mem x o)
    (branch : It_branch_d ω T B) (cone : It_cone_d I ω B Q G d N W P)
    (dst : Smem_d I d N W) (tr : M.TransitiveSet N)
    (root : Rd_entry_d o e P) (ea : Rd_entry_d A₀ A e) (es : Rd_entry_d S₀ S e)
    (space : Fseq_space_d I ω A F) (proj : Tp_projection_d I ω ω A F S x) :
    ∃ C L, It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L := by
  obtain ⟨q,fq,path,coord⟩ := proj
  have oc := tree.root o empty
  obtain ⟨X,R,_,_,_,mdl,_,_⟩ := (tree.sources o c oc).objects
  have sN := (cone.elementary o e c X R root oc mdl).1.1.output_mem_of_pairMember es
  obtain ⟨C,L,tab⟩ := cone.prefix_schedule_l Z CM tree.omega tree.diagram branch tr sN space fq path
  exact ⟨C,L,tab.function,fun _ _ => tab.row_truth_l Z tree empty branch cone dst tr root ea es fq coord,
    fun _ _ _ _ => tab.compatible_l Z tree.omega tree.diagram branch cone dst tr fq⟩

end YesMetaZFC.SetTheory.LargeCardinal
