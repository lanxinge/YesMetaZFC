import YesMetaZFC.SetTheory.LargeCardinal.Extender.RelativeTable
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal
open scoped YesMetaZFC.Tactic.Slim

/-! # 用高一处内部基数层覆盖全部测试
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e R S d f P i x a A V n h D α β μ B T K K' : M.Domain}

variable {Y W Q E : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "Kp" => ZF.models_kpi_l Z

/-- 所有混合元数测试的输入域只由有限幂子集决定。 -/
theoremₛ Ek_tests_d.agree_l (src : Ep_source_d I ω d K V R)
    (dst : Ep_source_d I ω d K' X S) (od : M.IsOrdinal d) (both : Ea_agree_d ω d V X)
    (tests : Ek_tests_d ω d V P) : Ek_tests_d ω d X P := by
  have back : Ea_subset_d ω d X V := fun n D A nw h sub => (both _ _ _ nw h sub).mpr
  intro B
  refine (tests B).trans ⟨?_,?_⟩
  · intro test
    have low := ((Ek_test_d.word_l k (src.finite_l k)).mp test).2
    exact ⟨both.subset_l.words_l Z src dst od test.1 low,test.2⟩
  intro test
  have low := ((Ek_test_d.word_l k (dst.finite_l k)).mp test).2
  exact ⟨back.words_l Z dst src od test.1 low,test.2⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (acc : Ra_acceptable_d k A α) (wm : M.mem ω μ) (card : Ra_card_d μ X) (dm : M.mem d μ)
include hw oa lx acc wm card dm

/-- 取实际高度为 μ 的 Jensen 层 T。d 的有限列空间在 T 中，
由可接受性，它在整个供体中的子集也都在 T 中。故可在供体内一次分离出
所有 d 上的测试，并由 μ 覆盖它们。 -/
theoremₛ Ek_tests_d.cover_l (tests : Ek_tests_d ω d X P) :
    M.mem P X ∧ ∃ T e, M.mem T X ∧ M.TransitiveSet T ∧ M.MemberSubset P T ∧
      M.mem e X ∧ Fn0_d μ T e ∧ ∀ a, M.mem a T → ∃ i, Rd_entry_d i a e := by
  haveₛ⟨β,T,ba,lim,lt,ht⟩ := card.level_l Z hw oa lx wm
  have tx := ja_value_mem_l Kp ba lt lx
  have tr := ja_value_trans_l Kp lx
  have dt := ((ht _).mp dm).1
  haveₛ⟨K,kt,space⟩ := ja_fseq_space_l Z hw lim lt ((ht _).mp wm).1 dt
  have kx := tr _ tx _ kt
  have low a : M.mem a P ↔ M.mem a X ∧ M.MemberSubset a K :=
    (tests a).trans (Ek_test_d.word_l k space)
  have pt : M.MemberSubset P T := by
    intro a ap
    obtain ⟨ax,ak⟩ := (low _).mp ap
    exact card.subset_l Z hw oa lx ba lim lt ht acc kt ax ak
  let φ : Delta0UnarySchema 1 := {code := closedₛ set! (x K) ⟪x ⊆ K⟫, delta0 := deltaₛ .atom ..}
  haveₛ⟨B,bx,bs⟩ := ja_separation_l Z oa lx tx φ envₛ[K] (by rowₛ)
  have eq : P = B := by
    apply Z.1.eq_of_same_members
    intro a
    have read : φ.toUnarySchema.denote envₛ[K] a ↔ M.MemberSubset a K := by
      simp only [φ,schema_eval,Formula.satisfies_subset_iff]
      rfl
    rw [bs,read]
    exact ⟨fun ap => ⟨pt _ ap,((low _).mp ap).2⟩,fun h => (low _).mpr ⟨tr _ tx _ h.1,h.2⟩⟩
  haveₛ⟨f,fx,inj⟩ := ja_level_number_l Z hw lim.1 lt (card.limit_l Z hw oa lx wm) ht oa lx tx
  haveₛ⟨e,ex,fe,onto,_⟩ := ja_retract_l Z oa lx card.1 tx ⟨d,dt⟩ fx inj
  exact ⟨eq.symm ▸ bx,T,e,tx,ja_value_trans_l Kp lt,pt,ex,fn0_of_function_l k fe,
    fun a at' => (onto _ at').imp fun _ h => h.2⟩

omit hw oa lx acc wm card dm in
theoremₛ Ea_subset_d.card_l (src : Ep_source_d I ω μ K X R) (dst : Ep_source_d I ω μ K' Y S)
    (sub : Ea_subset_d ω μ X Y) (cy : Ra_card_d μ Y) : Ra_card_d μ X := by
  refine ⟨src.cardinal_mem,cy.2.1,?_⟩
  rintro i im ⟨f,fx,inj⟩
  apply cy.2.2 i im
  refine ⟨f,sub.relation_l Z src dst fx ?_,inj⟩
  intro p pf
  haveₛ⟨a,am,b,bi,key⟩ := inj.1.1 p pf
  exact ⟨a,am,b,cy.2.1.transitive _ im _ bi,key⟩

/-- 表的输入只需是供体中的测试，不必穷尽供体的测试域。 -/
theoremₛ Ek_table_d.transport_l (src : Ep_source_d I ω μ K X R) (dst : Ep_source_d I ω μ K' Y S)
    (sub : Ea_subset_d ω μ X Y) (table : Ek_table_d ω d μ V W E) (ex : M.mem E X) : M.mem E Y := by
  haveₛ⟨P,Q,p,q,f⟩ := table
  haveₛ⟨D,dom⟩ := ek_tests_l k ω d X
  haveₛ⟨_,T,e,tx,tr,dt,ix,fn,onto⟩ := dom.cover_l Z hw oa lx acc wm card dm
  have pt : M.MemberSubset P T := by
    intro a ap
    haveₛ⟨v,_,av⟩ := f.2.1 _ ap
    exact dt _ ((dom _).mpr ⟨(rd_entry_transitive_l src.transitive ex av).1,((p _).mp ap).2⟩)
  exact sub.indexed_rows_l Z src dst card.2.1 tr tx ix fn onto pt ex f fun _ _ h =>
    ((Ek_test_d.word_l k (src.finite_l k)).mp ((q _).mp (f.bound_l h).2)).2

end YesMetaZFC.SetTheory.LargeCardinal
