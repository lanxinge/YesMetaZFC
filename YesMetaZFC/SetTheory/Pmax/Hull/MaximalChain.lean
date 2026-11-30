import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Choice
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

/-! # 对实际节点集凭其良序枚举构造极大链 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Mb_comp_d / mb_comp_m (a b R) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ rd_entry0_sat_l(a,b,R) ∨ rd_entry0_sat_l(b,a,R)⟫

theorem Mb_comp_d.symm_l {a b R : M.Domain} (h : Mb_comp_d a b R) : Mb_comp_d b a R :=
  h.elim (fun e => .inl e.symm) (fun p => .inr p.symm)

private set_predicate Mb_check_d / mb_check_m (e R t g i a) in M :=
  ⟪∀ j ∈ i, ∀ b, rd_entry0_sat_l(j,t,g) → rd_entry0_sat_l(j,b,e) → Mb_comp_d(a,b,R)⟫

private set_predicate Mb_step_d / mb_step_m (e R o t g v) in M :=
  ⟪∃ i a, (∀ j, j ∈ i ↔ ∃ q, rd_entry0_sat_l(j,q,g)) ∧ rd_entry0_sat_l(i,a,e) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(v,t) ∧ Mb_check_d(e,R,t,g,i,a)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(v,o) ∧ ¬ Mb_check_d(e,R,t,g,i,a)))⟫

set_predicate Mb_chain_d / mb_chain_m (A R B) in M :=
  ⟪B ⊆ A ∧ (∀ x ∈ B, ∀ y ∈ B, Mb_comp_d(x,y,R)) ∧
    ∀ x ∈ A, (∀ y ∈ B, Mb_comp_d(x,y,R)) → x ∈ B⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
/-- 递归只记每个索引的接收标志。最终链包含所有曾被接收的节点。 -/
theorem mb_chain_exists_l {A R : M.Domain} : ∃ B, Mb_chain_d A R B := by
  classical
  let kp := ZF.modelsKP Z
  obtain ⟨τ,e,oτ,ef,es⟩ := ZFC.ordinal_enum_l CM I A
  obtain ⟨o,empty⟩ := KP.exists_empty kp
  obtain ⟨t,succ⟩ := KP.exists_successor kp o
  have ne : o ≠ t := fun e => empty o (e.symm ▸ succ.predecessor_mem)
  obtain ⟨F,flags⟩ := KP.exists_pair kp o t
  let ρ : Env M 4 := ⟨fun i => [e,R,o,t].get i,fun _ => o⟩
  let φ : BinarySchema 4 := {code := closedₛ mb_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  have sat g v : φ.denote ρ g v ↔ Mb_step_d e R o t g v := readₛ mb_step_sat_l Z.1 ..
  have into : M.MapsSequencesInBelowInto I (φ.denote ρ) τ F := by
    intro g v _ h
    obtain ⟨_,_,_,_,hit | miss⟩ := (sat g v).mp h
    · exact (flags v).mpr (.inr hit.1)
    · exact (flags v).mpr (.inl miss.1)
  have functional : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) τ F := by
    rintro g ⟨_,i,it,_,fn⟩
    obtain ⟨a,_,ia⟩ := ef.2.2 i it
    have fixed {j b} (d : M.IsDomainOf I j g) (jb : Rd_entry_d j b e) : j = i ∧ b = a := by
      have eq := Z.1.eq_of_same_members j i fun x => (d x).trans (fn.2.1 x).symm
      exact ⟨eq,ef.1.2 i b a (eq ▸ jb) ia⟩
    by_cases ok : Mb_check_d e R t g i a
    · refine ⟨t,(sat g t).mpr ⟨i,a,fn.2.1,ia,.inl ⟨rfl,ok⟩⟩,fun v hv => ?_⟩
      obtain ⟨j,b,d,jb,h⟩ := (sat g v).mp hv
      obtain ⟨rfl,rfl⟩ := fixed d jb
      exact h.elim And.left (fun h => (h.2 ok).elim)
    · refine ⟨o,(sat g o).mpr ⟨i,a,fn.2.1,ia,.inr ⟨rfl,ok⟩⟩,fun v hv => ?_⟩
      obtain ⟨j,b,d,jb,h⟩ := (sat g v).mp hv
      obtain ⟨rfl,rfl⟩ := fixed d jb
      exact h.elim (fun h => (ok h.2).elim) And.left
  obtain ⟨G,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ oτ oτ (.inl rfl) functional into
  have fn := run.1.2
  have law {i a} (ia : Rd_entry_d i a e) : Rd_entry_d i t G ↔
      ∀ j, M.mem j i → ∀ b, Rd_entry_d j t G → Rd_entry_d j b e → Mb_comp_d a b R := by
    have it := ef.input_mem_of_pairMember ia
    obtain ⟨v,_,iv⟩ := fn.2.2 i it
    obtain ⟨g,rest,body⟩ := run.2 i it v iv
    obtain ⟨j,b,d,jb,step⟩ := (sat g v).mp body
    have fg := rest.isSetFunctionFromTo fn (oτ.transitive.memberSubset it)
    have ej := Z.1.eq_of_same_members j i fun u => (d u).trans (fg.2.1 u).symm
    subst j
    have eb := ef.1.2 i b a jb ia
    subst b
    have check : Mb_check_d e R t g i a ↔
        ∀ j, M.mem j i → ∀ b, Rd_entry_d j t G → Rd_entry_d j b e → Mb_comp_d a b R :=
      ⟨fun h j ji b jt jb => h j ji b ((rest.2 j t).mpr ⟨ji,jt⟩) jb,
       fun h j ji b jt jb => h j ji b ((rest.2 j t).mp jt).2 jb⟩
    constructor
    · intro yes
      have vt := fn.1.2 i v t iv yes
      exact check.mp (step.elim And.right fun no => (ne (no.1.symm.trans vt)).elim)
    · intro yes
      exact (step.elim And.left (fun h => (h.2 (check.mpr yes)).elim)) ▸ iv
  let η : Env M 2 := ⟨Fin.cases e (fun _ => G),fun _ => t⟩
  let ψ : UnarySchema 3 := {code := closedₛ .existsE (.conj (rd_entry0_m .newest (.bound 1) (.bound 3))
    (rd_entry0_m .newest (.bound 2) (.bound 4)))}
  let η' := η.push t
  have read a : ψ.denote η' a ↔ ∃ i, Rd_entry_d i a e ∧ Rd_entry_d i t G := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨B,sep⟩ := ZF.separation_exists_d Z ψ η' A
  have row a : M.mem a B ↔ M.mem a A ∧ ∃ i, Rd_entry_d i a e ∧ Rd_entry_d i t G :=
    (sep a).trans (and_congr Iff.rfl (read a))
  refine ⟨B,fun a ha => ((row a).mp ha).1,?_,?_⟩
  · intro a ha b hb
    obtain ⟨_,i,ia,it⟩ := (row a).mp ha
    obtain ⟨_,j,jb,jt⟩ := (row b).mp hb
    have ii := ef.input_mem_of_pairMember ia
    have jj := ef.input_mem_of_pairMember jb
    rcases oτ.wellOrder.linear.compare i ii j jj with eq | ij | ji
    · have e := Z.1.eq_of_same_members i j eq
      exact .inl (ef.1.2 j a b (e ▸ ia) jb)
    · exact ((law jb).mp jt i ij a it ia).symm_l
    · exact (law ia).mp it j ji b jt jb
  · intro a aa h
    obtain ⟨i,_,ia⟩ := es a aa
    have it := (law ia).mpr fun j _ b jt jb => h b ((row b).mpr ⟨ef.output_mem_of_pairMember jb,j,jb,jt⟩)
    exact (row a).mpr ⟨aa,i,ia,it⟩

end YesMetaZFC.SetTheory.Pmax
