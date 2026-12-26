import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.MeasuredTrees
import YesMetaZFC.SetTheory.LargeCardinal.Demand.QuotientHeight
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingComplement
open scoped YesMetaZFC.Tactic.Slim

/-! # 统一不可达字母表上的两棵 Martin–Solovay 树

正侧测度树的序数互补树表示负侧，反过来也一样。
给定待保持的完备度后先控制测度支撑，再取一个共同的不可达高度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Ms_scheme_d (ω β P U L e θ C J Y F : M.Domain) : Prop where
  clock : M.IsOmega ω
  order : M.IsOrdinal β
  high : M.mem ω β
  regular : M.IsRegularCardinal I θ
  strong : M.IsStrongLimitCardinal I θ
  small : M.CardinalLessOrEqual I U ω
  pool : Rq_complete_pool_d ω P β U
  list : Fseq_space_d I ω U L
  index : M.IsSetInjectionFromTo I e L ω
  budget : Rq_complement_budget_d Z ω P U β θ θ J
  charts : Rq_pool_quotients_d Z ω P θ U C J
  pair : M.IsCartesianProduct I Y ω θ
  words : Fseq_space_d I ω Y F

structure Ms_sign_d (b : Bool) (ω B X P U e θ J Y F Q D T W : M.Domain) : Prop where
  pair : M.IsCartesianProduct I Q ω P
  space : Fseq_space_d I ω Q D
  original : Tree_d D T
  tree : Tree_d F W
  nodes : ∀ p, M.mem p W ↔ M.mem p F ∧ Rq_complement_node_d ω P Q T U e θ J θ p
  measured : ∀ x, Fn0_d ω ω x →
    (Tp_projection_d I ω ω Q D T x ↔ Td_measured_projection_d ω P Q T U x)
  projection : ∀ x, M.mem x B → (Tp_projection_d I ω ω Y F W x ↔ if b then M.mem x X else ¬ M.mem x X)

variable {ω β P U L e θ C J Y F : M.Domain}

theoremₛ ms_chart_l (CM : M.Models ZFC) {ν A} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    (above : M.mem ω θ) (small : M.CardinalLessOrEqual I P ν) (inf : M.IsInfiniteCardinal I ω ν)
    (nt : M.mem ν θ) (charts : Rq_pool_quotients_d Z ω P θ U C J)
    {u c X G α q} (uc : Rd_entry_d u c J) (code : Rd_quad_d c X G α q)
    (words : Fseq_space_d I ω P A) : α = θ := by
  obtain ⟨n,X',G',δ,q',nw,code',fx,ultra,h⟩ := charts.row u c uc
  obtain ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l code'
  have sub : M.MemberSubset X A := fun f hf => (words f).mpr ⟨n,nw,(rq_words_l Z).mp fx f |>.mp hf⟩
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨j,hj⟩ := ZF.fseq_bound_l I Z hw inf small words
  exact h.height_l Z CM hw above reg strong (ZF.exists_compositionInjection Z I hi hj) nt ultra

theoremₛ ms_scheme_l (CM : M.Models ZFC) {ν} (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (wb : M.mem ω β) (bt : M.mem β θ)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    (inf : M.IsInfiniteCardinal I ω ν) (nt : M.mem ν θ) (size : M.CardinalLessOrEqual I P ν)
    (count : M.CardinalLessOrEqual I U ω) (pool : Rq_complete_pool_d ω P β U) :
    ∃ L e C J Y F, Ms_scheme_d Z ω β P U L e θ C J Y F := by
  have wt := strong.1.1.transitive _ bt _ wb
  obtain ⟨L,words,i,ii⟩ := ZF.fseq_countable_space_l I Z hw count
  obtain ⟨C,J,charts⟩ := rq_pool_quotients_l Z CM hw strong.1.1 ⟨ω,wt⟩ (pool.countably_complete_l wb)
  letₛ Y := ⟪ω × θ⟫ using I
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw Y
  letₛ A := ⟪U × P⟫ using I
  obtain ⟨H,finite⟩ := ZF.fseq_space_exists_l I Z hw A
  obtain ⟨D,support⟩ := ZF.fseq_space_exists_l I Z hw P
  obtain ⟨j,ji⟩ := id count
  obtain ⟨l,li⟩ := inf.2
  have bound := ZF.infinite_product_l I Z hw inf (ZF.exists_compositionInjection Z I ji li) size hA
  refine ⟨L,i,C,J,Y,F,hw,ob,wb,reg,strong,count,pool,words,ii,
    ⟨strong.1,bt,⟨A,H,ν,hA,finite,nt,ZF.fseq_bound_l I Z hw inf bound finite⟩,fun _ h => h,?_⟩,
    charts,hY,space⟩
  rintro u a ⟨c,X,G,α,q,uc,code,ha⟩
  exact ms_chart_l Z CM hw reg strong wt size inf nt charts uc code support ▸ ha

theoremₛ Ms_scheme_d.sign_l (CM : M.Models ZFC) (scheme : Ms_scheme_d Z ω β P U L e θ C J Y F)
    {B X Q D T W τ} (b : Bool) (baire : Baire_d I ω B)
    (power : M.IsPowerSetOf W ω) (bound : M.CardinalLessOrEqual I W τ) (tb : M.mem τ β)
    (prod : M.IsCartesianProduct I Q ω P) (space : Fseq_space_d I ω Q D) (tree : Tree_d D T)
    (exactness : ∀ x, Fn0_d ω ω x →
      (Tp_projection_d I ω ω Q D T x ↔ if b then ¬ M.mem x X else M.mem x X) ∧
      (Tp_projection_d I ω ω Q D T x ↔ Td_measured_projection_d ω P Q T U x)) :
    ∃ S, Ms_sign_d Z b ω B X P U e θ J Y F Q D T S := by
  obtain ⟨S,hS,nodes,proj⟩ := rq_complement_tree_l Z scheme.clock scheme.pair scheme.words
    (P := P) (Q := Q) (T := T) (U_t := U) (e := e) (θ := θ) (J := J)
  obtain ⟨A,H,ν,pa,ph,nt,⟨j,ji⟩⟩ := scheme.budget.words
  have ht := scheme.strong.1
  have high : ¬ M.CardinalLessOrEqual I θ H := fun ⟨g,gi⟩ =>
    ZF.cardinal_not_le_member_l I Z ht nt (ZF.exists_compositionInjection Z I gi ji)
  refine ⟨S,prod,space,tree,hS,nodes,fun x fx => (exactness x fx).2,fun x hx => ?_⟩
  have fx := fn0_of_function_l (ZF.modelsKP Z) ((baire.2 x).mp hx)
  obtain ⟨side,measured⟩ := exactness x fx
  have test := rq_checks_exact_l Z CM (Q := Q) (T := T) (x := x) scheme.clock scheme.small power bound scheme.order tb
    scheme.high scheme.pool pa ph ht.1 high scheme.charts scheme.list scheme.index
    scheme.budget.above scheme.budget.labels
  refine (proj x fx).trans (test.trans ((not_congr (measured.symm.trans side)).trans ?_))
  cases b
  · exact Iff.rfl
  · exact ⟨Classical.byContradiction,fun h no => no h⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在一份固定编号上同时给出两侧的序数表示。θ 严格低于原可测基数。 -/
theoremₛ Tc_low_d.scale_trees_l {ω η m B X i δ β} (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω m) (meas : Measurable_d I m) (base : Baire_d I ω B)
    (low : Tc_low_d I ω η m B X) (row : Rd_entry_d i δ η) (above : M.mem ω β) (below : M.mem β δ)
    (strong : M.IsStrongLimitCardinal I β) :
    ∃ P U L e θ C J Y F Q D T S W W', M.mem θ m ∧ Ms_scheme_d Z ω β P U L e θ C J Y F ∧
      Ms_sign_d Z true ω B X P U e θ J Y F Q D S W ∧
      Ms_sign_d Z false ω B X P U e θ J Y F Q D T W' := by
  have hw := base.1
  obtain ⟨Γ,Y₀,F₀,T₀,S₀,A,τ,χ,P,Q,D,T,S,U,tower,⟨μ,mm,small⟩,_,truth⟩ :=
    low.absorb_l CM hw seq bound meas row above below
  obtain ⟨K,read,up⟩ := measurable_inaccessible_reflect_l CM hw meas
  obtain ⟨ν,nk,mn⟩ := up _ mm
  obtain ⟨nm,wn,rn,_⟩ := (read ν).mp nk
  have bm := meas.1.1.transitive _ (bound.output_mem_of_pairMember row) _ below
  obtain ⟨θ,tk,nt,bt⟩ : ∃ θ, M.mem θ K ∧ M.mem ν θ ∧ M.mem β θ := by
    rcases meas.1.1.compare_eq_l Z.1 nm bm with eq | nb | bn
    · obtain ⟨θ,hθ,lt⟩ := up _ nm
      exact ⟨θ,hθ,lt,eq ▸ lt⟩
    · obtain ⟨θ,hθ,lt⟩ := up _ bm
      exact ⟨θ,hθ,((read θ).mp hθ).2.2.1.isCardinal.1.transitive _ lt _ nb,lt⟩
    · obtain ⟨θ,hθ,lt⟩ := up _ nm
      exact ⟨θ,hθ,lt,((read θ).mp hθ).2.2.1.isCardinal.1.transitive _ lt _ bn⟩
  obtain ⟨tm,_,reg,limit⟩ := (read θ).mp tk
  have inf : M.IsInfiniteCardinal I ω ν :=
    ⟨rn.isCardinal,ZF.exists_inclusionInjection Z I (rn.isCardinal.1.transitive _ wn)⟩
  obtain ⟨f,fi⟩ := small
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (rn.isCardinal.1.transitive _ mn)
  have pool : Rq_complete_pool_d ω P β U := by
    intro v hv
    obtain ⟨n,V,nw,words,ultra,full⟩ := tower.specified _ hv
    exact ⟨n,V,nw,(rq_words_l Z).mpr words,ultra,full⟩
  obtain ⟨L,e,C,J,Y,F,scheme⟩ := ms_scheme_l Z CM hw strong.1.1 above bt reg limit inf nt
    (ZF.exists_compositionInjection Z I fi li) tower.countable pool
  have tb := tm_power_l CM strong above tower.power tower.cardinal
  obtain ⟨g,gi⟩ := tower.cardinal.2.symm Z I
  have size : M.CardinalLessOrEqual I A τ := ⟨g,gi.1⟩
  obtain ⟨W,pos⟩ := scheme.sign_l Z CM (X := X) true base tower.power size tb tower.pair tower.words tower.negative
    fun x fx => by
      obtain ⟨_,side,_,hit⟩ := tower.exactness x fx
      exact ⟨side.symm.trans (truth x fx).2,hit⟩
  obtain ⟨W',neg⟩ := scheme.sign_l Z CM (X := X) false base tower.power size tb tower.pair tower.words tower.positive
    fun x fx => by
      obtain ⟨side,_,hit,_⟩ := tower.exactness x fx
      exact ⟨side.symm.trans (truth x fx).1,hit⟩
  exact ⟨P,U,L,e,θ,C,J,Y,F,Q,D,T,S,W,W',tm,scheme,pos,neg⟩

end YesMetaZFC.SetTheory.LargeCardinal
