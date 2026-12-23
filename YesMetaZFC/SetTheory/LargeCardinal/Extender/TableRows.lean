import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableCountable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableLine
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEvaluationImage
open scoped YesMetaZFC.Tactic.Slim

/-! # 可数测试表和位置列逐站传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d d' P i x a A V n t H D F q p v : M.Domain}
variable {E B C J Q T U W K m K' K₁ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : Ep_source_d I ω d K V R) (next : Ep_source_d I ω d' K' W S)
    (dst : Ep_source_d I ω d' K₁ U T) (od : M.IsOrdinal d')
    (sub : Ea_subset_d ω d' W U) (map : Ra_delta_map_d k V W j)
include src next dst od sub map

/-- 整列位置在超幂中固定，再把自然数和有限列之间的关系送到下一站。 -/
theoremₛ Ek_positions_d.move_l (q : Ek_positions_d ω V Q) : Ek_positions_d ω U Q := by
  haveₛ⟨_,D,dv,fn⟩ := src.function_l Z q.1 q.2.1
  haveₛ⟨H,_,dh⟩ := map.inject.1.2.2 _ dv
  have hw := src.omega
  have tv := src.transitive
  have cl := (src.generated_source_l Z).closed
  have move : Rd_entry_d Q Q j := by
    apply map.fixed_line_l Z hw tv src.omega_mem q.1 dh fn
    intro i t it
    haveₛ⟨n,nw,ft⟩ := q.2.2 i t it
    exact map.fixed_tuple_l Z hw tv cl src.omega_mem
      (fun x xw => map.natural_l Z hw tv xw (tv _ src.omega_mem _ xw)) nw ft
  have qw := map.inject.1.output_mem_of_pairMember move
  have qu := sub.word_relation_l Z next dst od qw (by
    intro p pq
    haveₛ⟨i,iw,t,_,key⟩ := q.2.1.1 _ pq
    haveₛ⟨n,nw,ft⟩ := q.2.2 i t ⟨p,key,pq⟩
    have tk := (next.finite_l k _).mpr ⟨n,nw,fn0_function_l k (ft.mono_target_l next.below)⟩
    exact ⟨i,next.below _ iw,t,tk,key⟩)
  exact ⟨qu,q.2.1.retarget_l fun _ _ it => (rd_entry_transitive_l dst.transitive qu it).2,q.2.2⟩

/-- 在超幂里同时截断可数多个测试，再利用有限列编号搬运整张结果图。 -/
theoremₛ Ek_list_d.move_l (table : Ek_table_d ω d d' V U E)
    (image : Ex_derived_d j K' E) (list : Ek_list_d ω d V B) :
    ∃ C, Ek_list_d ω d' U C ∧ Ek_send_d B C E := by
  haveₛ⟨_,D,dv,fn⟩ := src.function_l Z list.1 list.2.1
  haveₛ⟨H,hw,dh⟩ := map.inject.1.2.2 _ dv
  haveₛ⟨F,bf,ff,row⟩ := map.line_l Z src.omega src.transitive src.omega_mem list.1 dh fn
  have fw := map.inject.1.output_mem_of_pairMember bf
  haveₛ⟨c,m⟩ := next.code
  let φ : BinarySchema 2 := {code := closedₛ set! (t i H F)
    ⟪∃ a ∈ H, ⌜rd_entry0_m⌝ₚ(i,a,F) ∧ t ∈ a⟫}
  haveₛ⟨C,P,cw,_,fc,cs⟩ := sc_separation_function_l Z next.omega next.transitive m next.theory φ
    (by simp only [φ,schema_read]; exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))
    envₛ[H,F] (by rowₛ) next.omega_mem next.finite.mem_l
  have read i X (ix : Rd_entry_d i X C) t :
      M.mem t X ↔ M.mem t K' ∧ ∃ a, M.mem a H ∧ Rd_entry_d i a F ∧ M.mem t a := by
    simp only [cs _ _ ix,φ,schema_eval,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  have low i X (ix : Rd_entry_d i X C) : M.MemberSubset X K' := fun _ tx => ((read _ _ ix _).mp tx).1
  have cu := sub.rows_l Z next dst od next.below cw fc low
  refine ⟨C,⟨cu,fc.retarget_l fun _ _ ix => (rd_entry_transitive_l dst.transitive cu ix).2,?_⟩,?_⟩
  · intro i X ix t tx
    haveₛ⟨n,nw,ft⟩ := (next.finite_l k _).mp (low _ _ ix _ tx)
    exact ⟨n,nw,fn0_of_function_l k ft⟩
  intro i A X ia ix
  have av := (list.2.1.bound_l ia).2
  haveₛ⟨Y,ay⟩ := table.total_l (X := A) ⟨av,list.2.2 i A ia⟩
  haveₛ⟨J,aj,cut⟩ := image _ _ ay
  haveₛ⟨a,ah,fa⟩ := ff.2.1 _ (fn.bound_l ia).1
  obtain rfl := map.inject.1.1.2 _ _ _ (row i A a ia fa) aj
  suffices X = Y from this.symm ▸ ay
  apply Z.1.eq_of_same_members
  intro t
  rw [read _ _ ix,cut]
  refine and_congr_right fun _ => ⟨?_,fun ta => ⟨a,ah,fa,ta⟩⟩
  rintro ⟨v,_,iv,tv⟩
  exact (fn0_function_l k ff).1.2 _ _ _ iv fa ▸ tv

end YesMetaZFC.SetTheory.LargeCardinal
