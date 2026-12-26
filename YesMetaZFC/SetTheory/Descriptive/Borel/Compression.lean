import YesMetaZFC.SetTheory.Descriptive.Borel.Thinning
import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence
open scoped YesMetaZFC.Tactic.Slim

/-! # 良基布尔递归的逐点压缩

先按节点编号列出直接子节点的码，再对这一族取首次出现的下标。
同一个规则处理任意良基依赖图，不要求不同节点的子图互不相交。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

/-- f 编号，G 保存已经完成的码，H 按编号列出当前节点的各个输入。 -/
set_predicate Ib_inputs_d / ib_inputs_m (T R f G a H) in M using J :=
  ⟪Formula.satisfies_isRelation_iff(H) ∧
    (∀ i c, Rd_entry_d(i,c,H) ↔ ∃ b ∈ T, Rd_entry_d(b,a,R) ∧ Rd_entry_d(b,i,f) ∧ Rd_entry_d(b,c,G))⟫

set_predicate Ib_rule_d / ib_rule_m (ω A S B α T R N F f G a c) in M using J :=
  ⟪(∃ s, Rd_entry_d(a,s,F) ∧ Bbasic_d(s,c)) ∨
    ((¬ (∃ s, Rd_entry_d(a,s,F))) ∧ ∃ H d, Ib_inputs_d(T,R,f,G,a,H) ∧ Ib_join_d(ω,A,S,B,α,H,d) ∧
      ((a ∈ N ∧ Bneg_d(ω,d,c)) ∨ (a ∉ N ∧ Formula.satisfies_extensionalEq_iff_eq(c,d))))⟫

structure Ib_data_d (S T R N F : M.Domain) : Prop where
  wf : Wf_rel_d T R
  labels : M.IsSetFunction J F
  literal : ∀ a s, Rd_entry_d a s F → M.mem s S ∧ ¬ M.mem a N

structure Ib_table_d (ω A S B α T R N F f G : M.Domain) : Prop where
  function : M.IsSetFunction J G
  domain : M.IsDomainOf J T G
  valid : ∀ a c, Rd_entry_d a c G → Bcode_d J ω A S c
  step : ∀ a c, Rd_entry_d a c G → Ib_rule_d J ω A S B α T R N F f G a c

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ib_inputs_d.congr_l {T R f G G' a H H'}
    (agree : ∀ b c, M.mem b T → Rd_entry_d b a R → (Rd_entry_d b c G ↔ Rd_entry_d b c G'))
    (h : Ib_inputs_d I T R f G a H) (h' : Ib_inputs_d I T R f G' a H') : H = H' := by
  apply h.1.eq_of_pairMember_iff hZF.1 h'.1
  intro i c
  refine (h.2 i c).trans ((Iff.intro ?_ ?_).trans (h'.2 i c).symm)
  · rintro ⟨b,hb,ba,bi,bc⟩
    exact ⟨b,hb,ba,bi,(agree b c hb ba).mp bc⟩
  · rintro ⟨b,hb,ba,bi,bc⟩
    exact ⟨b,hb,ba,bi,(agree b c hb ba).mpr bc⟩

theoremₛ Ib_inputs_d.family_l {ω α A S T R f G a H}
    (number : M.IsSetInjectionFromTo I f T α) (fn : M.IsSetFunction I G)
    (valid : ∀ b c, M.mem b T → Rd_entry_d b a R → Rd_entry_d b c G → Bcode_d I ω A S c)
    (h : Ib_inputs_d I T R f G a H) : Bfam_d I ω α A S H := by
  refine ⟨⟨h.1,?_⟩,?_⟩
  · intro i c d ic id
    obtain ⟨b,_,_,bi,bc⟩ := (h.2 i c).mp ic
    obtain ⟨u,_,_,ui,ud⟩ := (h.2 i d).mp id
    exact fn.2 b c d bc (number.2 u b i ui bi ▸ ud)
  · intro i c ic
    obtain ⟨b,hb,ba,bi,bc⟩ := (h.2 i c).mp ic
    exact ⟨number.1.output_mem_of_pairMember bi,valid b c hb ba bc⟩

theoremₛ ib_inputs_l {α T R f G a C}
    (number : M.IsSetInjectionFromTo I f T α) (fn : M.IsSetFunction I G)
    (ready : ∀ b, M.mem b T → Rd_entry_d b a R → ∃ d, M.mem d C ∧ Rd_entry_d b d G) :
    ∃ H, Ib_inputs_d I T R f G a H := by
  letₛ X := ⟪α ∪ C⟫
  obtainₛ H, rel, read := ⟪i, c ∈ X | ∃ b ∈ T, Rd_entry_d(b,a,R) ∧ Rd_entry_d(b,i,f) ∧ Rd_entry_d(b,c,G)⟫ using I
  refine ⟨H,rel.1,fun i c => (read i c).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨b,hb,ba,bi,bc⟩
  obtain ⟨d,hd,bd⟩ := ready b hb ba
  exact ⟨(hX i).mpr (Or.inl (number.1.output_mem_of_pairMember bi)),
    (hX c).mpr (Or.inr (fn.2 b d c bd bc ▸ hd)),b,hb,ba,bi,bc⟩

theoremₛ Ib_rule_d.unique_l {ω A S B α T R N F f G H a c d}
    (ord : M.IsOrdinal α) (labels : M.IsSetFunction I F)
    (agree : ∀ b v, M.mem b T → Rd_entry_d b a R → (Rd_entry_d b v G ↔ Rd_entry_d b v H))
    (h : Ib_rule_d I ω A S B α T R N F f G a c) (k : Ib_rule_d I ω A S B α T R N F f H a d) :
    c = d := by
  rcases h with ⟨s,hs,left⟩ | ⟨no,U,u,hU,hu,p⟩ <;> rcases k with ⟨t,ht,right⟩ | ⟨none,V,v,hV,hv,q⟩
  · exact bbasic_unique_l I hZF.1 left (labels.2 _ _ _ ht hs ▸ right)
  · exact (none ⟨s,hs⟩).elim
  · exact (no ⟨t,ht⟩).elim
  · have eq := hU.congr_l hZF agree hV
    subst V
    have eq := hu.unique_l hZF ord hv
    subst v
    rcases p with ⟨h,hc⟩ | ⟨h,rfl⟩ <;> rcases q with ⟨k,hd⟩ | ⟨k,rfl⟩
    · exact bneg_unique_l I hZF.1 hc hd
    · exact (k h).elim
    · exact (h k).elim
    · rfl

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable {ω ρ A S B α T R N F f G : M.Domain} (cap : Ib_closure_d I ω ρ A S B α)
    (data : Ib_data_d I S T R N F) (number : M.IsSetInjectionFromTo I f T α)
include cap data number

theoremₛ ib_table_l : ∃ G, Ib_table_d I ω A S B α T R N F f G := by
  obtain ⟨C,all⟩ := bcode_universe_l I hZF ω A S
  let η : Env M 10 := envₛ[ω,A,S,B,α,T,R,N,F,f]
  let φ : BinarySchema 11 := {
    code := closedₛ ib_rule_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 2) (.bound 1) .newest }
  have sat H a c : φ.denote (η.push H) a c ↔ Ib_rule_d I ω A S B α T R N F f H a c :=
    readₛ ib_rule_sat_l I hZF.1 ..
  have total a H (ha : M.mem a T) (fn : M.IsSetFunction I H)
      (ready : ∀ b, M.mem b T → Rd_entry_d b a R → ∃ d, M.mem d C ∧ M.PairMember I b d H) :
      ∃ c, M.mem c C ∧ φ.denote (η.push H) a c := by
    by_cases test : ∃ s, Rd_entry_d a s F
    · obtain ⟨s,hs⟩ := test
      obtain ⟨c,hc⟩ := bbasic_exists_l I (ZF.modelsKP hZF) s
      exact ⟨c,(all c).mpr (bbasic_correct_l I hZF cap.space.clock cap.space.addresses
        (data.literal a s hs).1 hc).1,(sat H a c).mpr (Or.inl ⟨s,hs,hc⟩)⟩
    obtain ⟨U,input⟩ := ib_inputs_l hZF number fn ready
    have fam : Bfam_d I ω α A S U := input.family_l hZF number fn (fun b c hb ba bc => by
      obtain ⟨d,hd,bd⟩ := ready b hb ba
      exact (all c).mp (fn.2 b d c bd bc ▸ hd))
    obtain ⟨d,join,valid,_⟩ := cap.join_l hZF fam
    by_cases hn : M.mem a N
    · obtain ⟨c,neg,good,_⟩ := bneg_exists_l I hZF cap.space.clock cap.space.addresses cap.space.inc valid
      exact ⟨c,(all c).mpr good,(sat H a c).mpr (Or.inr ⟨test,U,d,input,join,Or.inl ⟨hn,neg⟩⟩)⟩
    · exact ⟨d,(all d).mpr valid,(sat H a d).mpr (Or.inr ⟨test,U,d,input,join,Or.inr ⟨hn,rfl⟩⟩)⟩
  have unique a G H c d (_ : M.mem a T) (_ : M.IsSetFunction I G) (_ : M.IsSetFunction I H)
      (eq : ∀ b v, M.mem b T → Rd_entry_d b a R → (M.PairMember I b v G ↔ M.PairMember I b v H))
      (hc : φ.denote (η.push G) a c) (hd : φ.denote (η.push H) a d) : c = d :=
    Ib_rule_d.unique_l hZF cap.source data.labels eq ((sat G a c).mp hc) ((sat H a d).mp hd)
  obtain ⟨G,fg,step⟩ := wf_bounded_recursion_l I (ht := total) (hu := unique) hZF data.wf
  exact ⟨G,fg.1,fg.2.1,fun a c ac => (all c).mp (fg.output_mem_of_pairMember ac),
    fun a c ac => (sat G a c).mp (step a c ac)⟩

/-- 任一真值表上按依赖关系归纳。赋值所用的全部参数都进入分离公式。 -/
theoremₛ Ib_table_d.value_l (table : Ib_table_d I ω A S B α T R N F f G)
    {x V} (hx : M.mem x B) (eval : Bsem_d I T R N F x V) :
    ∀ a c, Rd_entry_d a c G → (Bsat_d I ω A S c x ↔ M.mem a V) := by
  letₛ Bad := ⟪a ∈ T | ∃ c, Rd_entry_d(a,c,G) ∧ ¬ (Bsat_d(ω,A,S,c,x) ↔ a ∈ V)⟫ using I
  intro a c ac
  apply Classical.byContradiction
  intro wrong
  obtain ⟨u,hu,min⟩ := data.wf Bad (fun b hb => ((hBad b).mp hb).1)
    ⟨a,(hBad a).mpr ⟨(table.domain a).mpr ⟨c,ac⟩,c,ac,wrong⟩⟩
  obtain ⟨ht,d,ud,fail⟩ := (hBad u).mp hu
  have ih b t (hb : M.mem b T) (bu : Rd_entry_d b u R) (bt : Rd_entry_d b t G) :
      Bsat_d I ω A S t x ↔ M.mem b V :=
    Classical.byContradiction fun h => min b ((hBad b).mpr ⟨hb,t,bt,h⟩) bu
  apply fail
  rcases table.step u d ud with ⟨s,us,basic⟩ | ⟨none,H,k,inputs,join,op⟩
  · obtain ⟨hs,no⟩ := data.literal u s us
    exact ((bbasic_correct_l I hZF cap.space.clock cap.space.addresses hs basic).2 x).trans
      (bsem_leaf_l I eval data.labels ht no us).symm
  have fam := inputs.family_l hZF number table.function (fun b t _ _ => table.valid b t)
  obtain ⟨k',op',valid,read⟩ := cap.join_l hZF fam
  have eq := op'.unique_l hZF cap.source join
  subst k'
  have union : Bsat_d I ω A S k x ↔ ∃ b, M.mem b T ∧ Rd_entry_d b u R ∧ M.mem b V := by
    refine (read x hx).trans ⟨?_,?_⟩
    · rintro ⟨i,t,it,sat⟩
      obtain ⟨b,hb,bu,_,bt⟩ := (inputs.2 i t).mp it
      exact ⟨b,hb,bu,(ih b t hb bu bt).mp sat⟩
    · rintro ⟨b,hb,bu,bv⟩
      obtain ⟨t,bt⟩ := (table.domain b).mp hb
      obtain ⟨i,_,bi⟩ := number.1.2.2 b hb
      exact ⟨i,t,(inputs.2 i t).mpr ⟨b,hb,bu,bi,bt⟩,(ih b t hb bu bt).mpr bv⟩
  rcases op with ⟨neg,compl⟩ | ⟨pos,rfl⟩
  · obtain ⟨l,op,_,eqn⟩ := bneg_exists_l I hZF cap.space.clock cap.space.addresses cap.space.inc valid
    have eq := bneg_unique_l I hZF.1 op compl
    subst l
    refine (eqn x).trans ((not_congr union).trans (Iff.trans ?_ (bsem_node_l I eval ht).symm))
    have unlit : ¬ Blit_d I F x u := fun ⟨s,us,_⟩ => none ⟨s,us⟩
    have nu : ¬ Buni_d I N F u := fun h => h.1 neg
    simp only [unlit,nu,neg,false_or,true_and,false_and,or_false]
  · exact union.trans (bsem_union_l I eval ht pos none).symm

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ ib_address_bound_l {ω ξ D} (hw : M.IsOmega ω) (ord : M.IsOrdinal ξ)
    (fs : Fseq_space_d I ω ξ D) : ∃ α, M.IsOrdinal α ∧ M.CardinalLessOrEqual I D α := by
  have kp := ZF.modelsKP hZF
  have ow := hw.isOrdinal kp
  have bound α (o : M.IsOrdinal α) (a : M.MemberSubset ω α) (b : M.MemberSubset ξ α) :
      ∃ α, M.IsOrdinal α ∧ M.CardinalLessOrEqual I D α :=
    ⟨α,o,ZF.fseq_ordinal_bound_l I hZF hw o a (ZF.exists_inclusionInjection hZF I b) fs⟩
  rcases KP.ordinal_trichotomy_l kp ow ord with eq | lt | gt
  · exact bound ξ ord (eq ▸ fun _ h => h) (fun _ h => h)
  · exact bound ξ ord (ord.transitive ω lt) (fun _ h => h)
  · exact bound ω ow (fun _ h => h) (ow.transitive ξ gt)

theoremₛ ib_compress_l {ω B S X ρ A} (s : Ib_space_d I ω ρ A S) (ord : M.IsOrdinal ρ)
    (gap : Ib_gap_d I ω ρ A S B) (given : Ib_d I ω S B X) : Borel_d I ω A S B X := by
  obtain ⟨ξ,D,c,ox,finite,⟨T,R,N,F,pack,tree⟩,den⟩ := given
  obtain ⟨α,oa,g,inj⟩ := ib_address_bound_l hZF s.clock ox finite
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection hZF I tree.tree.1
  obtain ⟨f,number⟩ := ZF.exists_compositionInjection hZF I incl inj
  have data : Ib_data_d I S T R N F :=
    ⟨tree.wf,tree.leaf_fn,fun a t h => ⟨(tree.leaf a t h).2.1,(tree.leaf a t h).2.2.1⟩⟩
  have cap : Ib_closure_d I ω ρ A S B α := ⟨s,ord,oa,Or.inr gap⟩
  obtain ⟨G,table⟩ := ib_table_l hZF cap data number
  obtain ⟨z,empty,root⟩ := tree.root
  obtain ⟨d,zd⟩ := (table.domain z).mp root
  refine ⟨d,table.valid z d zd,fun x => (den x).trans (and_congr_right fun hx => ?_)⟩
  obtain ⟨V,val,_⟩ := bsem_exists_unique_l I hZF tree.wf N F x
  exact (bsat_root_l I hZF pack tree val empty).trans
    (table.value_l hZF cap data number hx val z d zd).symm

/-- 由先手应答秩界压缩任意给定的无穷 Borel 码。 -/
theoremₛ Wg_short_d.borel_l {ω B S E V L R K X ρ A} (ad : AD_d I)
    (short : Wg_short_d I ω B S E V L R K X ρ) (sub : M.MemberSubset X B)
    (addr : Fseq_space_d I ω ρ A) (given : Ib_d I ω S B X) : Borel_d I ω A S B X :=
  Classical.byContradiction fun bad => bad (ib_compress_l hZF
    ⟨short.frame.baire.1,short.infinite,addr,short.frame.space⟩ short.ordinal
    (short.gap_of_not_borel_l hZF ad sub addr bad) given)

end YesMetaZFC.SetTheory.Descriptive
