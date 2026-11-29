import YesMetaZFC.SetTheory.Ideal.Precipitous
import YesMetaZFC.SetTheory.FunctionConstruction

/-! # 从同步捕获重建原分割列的实际分支 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

include Z in
/-- 同一点捕获的两个正集有正的共同子集。极大反链由此唯一确定每一行，
    细化关系迫使两行之间的包含，最后直接用原替换得到分支图。 -/
theorem co_partition_captured_branch_l {ω κ J S F Y b : M.Domain}
    (seq : Id_part_seq_d ω κ J S F)
    (hit : ∀ n W, M.mem n ω → Rd_entry_d n W F →
      ∃ A, M.mem A W ∧ M.mem A Y ∧ M.mem b A)
    (meet : ∀ A B, M.mem A Y → M.mem B Y → M.mem b A → M.mem b B →
      ∃ C, Id_pos_d κ J C ∧ M.MemberSubset C A ∧ M.MemberSubset C B) :
    ∃ B, Id_part_branch_d ω F B := by
  let ρ : Env M 3 := ((⟨fun _ => F,fun _ => F⟩ : Env M 1).push Y).push b
  let φ : BinarySchema 3 := {
    body := .conj (.mem .newest (.bound 3)) (.conj (.mem (.bound 2) .newest)
      (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (.mem (.bound 1) .newest)))) }
  have read n A : φ.denote ρ n A ↔ M.mem A Y ∧ M.mem b A ∧ ∃ W, Rd_entry_d n W F ∧ M.mem A W := by
    simp only [φ, BinarySchema.denote, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff, rd_entry0_sat_l Z.1]
    rfl
  have total n (hn : M.mem n ω) : ∃ A, φ.denote ρ n A := by
    obtain ⟨W,nW⟩ := seq.2.2.1 n hn
    obtain ⟨A,aW,aY,ba⟩ := hit n W hn nW
    exact ⟨A,(read n A).mpr ⟨aY,ba,W,nW,aW⟩⟩
  have unique n (hn : M.mem n ω) A B (hA : φ.denote ρ n A) (hB : φ.denote ρ n B) : A = B := by
    obtain ⟨aY,ba,W,nW,aW⟩ := (read n A).mp hA
    obtain ⟨bY,bb,V,nV,bV⟩ := (read n B).mp hB
    have eq := seq.2.2.2.1 n W V nW nV
    exact (seq.2.2.2.2.1 n W hn nW).2.2.1 A aW B (eq.symm ▸ bV) (meet A B aY bY ba bb)
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z κ
  obtain ⟨B,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := P)
    total unique (fun n A hn hA => by
      obtain ⟨_,_,W,nW,aW⟩ := (read n A).mp hA
      exact (power A).mpr ((seq.2.2.2.2.1 n W hn nW).2.1 A aW).1.1)
  have edge {n A} (h : Rd_entry_d n A B) := (values n A).mp h
  refine ⟨B,?_,?_,fn.1.2,?_,?_,b,?_⟩
  · intro p hp
    obtain ⟨n,A,code⟩ := fn.1.1 p hp
    exact ⟨n,A,(edge ⟨p,code,hp⟩).1,code⟩
  · intro n hn
    obtain ⟨A,_,nA⟩ := fn.2.2 n hn
    exact ⟨A,nA⟩
  · intro n W A _ nW nA
    obtain ⟨_,_,V,nV,aV⟩ := (read n A).mp (edge nA).2
    exact (seq.2.2.2.1 n V W nV nW) ▸ aV
  · intro n m A C hn succ nA mC
    obtain ⟨aY,ba,W,nW,aW⟩ := (read n A).mp (edge nA).2
    obtain ⟨cY,bc,V,mV,cV⟩ := (read m C).mp (edge mC).2
    obtain ⟨A',a'W,sub⟩ := seq.2.2.2.2.2 n m W V C hn succ nW mV cV
    obtain ⟨D,d,da,dc⟩ := meet A C aY cY ba bc
    have eq := (seq.2.2.2.2.1 n W hn nW).2.2.1 A aW A' a'W ⟨D,d,da,fun x hx => sub x (dc x hx)⟩
    exact eq.symm ▸ sub
  · intro n A _ nA
    exact ((read n A).mp (edge nA).2).2.1

end YesMetaZFC.SetTheory.Pmax
