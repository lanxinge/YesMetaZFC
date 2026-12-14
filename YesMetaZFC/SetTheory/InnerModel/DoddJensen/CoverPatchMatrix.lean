import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchWindow

/-! # 同一索引满射上的矩阵测试

从 W 到 D 的逐点重编号和从 D 到 W 的恢复均在实际 Jensen 层内
按有界公式完成；允许满射有重复名字。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H D W T f : M.Domain}
variable (e : Extensional M) in
set_predicate Dj_pull_square_d / dj_pull_square_m (W f T i j) in M using e :=
  ⟪∃ u ∈ W, ∃ v ∈ W, rd_entry0_sat_l(i,u,f) ∧ rd_entry0_sat_l(j,v,f) ∧
    rd_entry0_sat_l(u,v,T)⟫

variable (e : Extensional M) in
set_predicate Dj_push_square_d / dj_push_square_m (D f T u v) in M using e :=
  ⟪∃ i ∈ D, ∃ j ∈ D, rd_entry0_sat_l(i,u,f) ∧ rd_entry0_sat_l(j,v,f) ∧
    rd_entry0_sat_l(i,j,T)⟫

theoremₛ dj_pull_square_delta_l {n} (W f T i j : Term n) :
    (dj_pull_square_m W f T i j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

theoremₛ dj_push_square_delta_l {n} (D f T u v : Term n) :
    (dj_push_square_m D f T u v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

/-- 在 D 上的实际有界表，逐项给出 f 的每对值所对应的精确真假。 -/
def Dj_read_square_d (D f A : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  Rw_bound_d D A ∧ ∀ i j u v, Rd_entry_d i u f → Rd_entry_d j v f →
    (Rd_entry_d i j A ↔ P u v)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (h : Dj_host_d κ H) (dh : M.mem D H) (wh : M.mem W H)
  (fh : M.mem f H) {P : M.Domain → M.Domain → Prop}
include Z h dh wh fh

theoremₛ Dj_host_d.pull_square_l (fn : Fn0_d D W f)
    (th : M.mem T H) (read : Dj_on_d W T P) :
    ∃ A, M.mem A H ∧ Dj_read_square_d D f A P := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_pull_square_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ dj_pull_square_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases f (fun _ => T)), fun _ => W⟩
  have sat i j : φ.denote ρ i j ↔ Dj_pull_square_d W f T i j :=
    readₛ dj_pull_square_sat_l Z.1 ..
  obtain_dep ⟨A,ah,tab⟩ := h.relation_l Z dh φ ρ
    (Fin.cases wh (Fin.cases fh (fun _ => th)))
  have ff := fn0_function_l k fn
  refine ⟨A,ah,tab.bounded_l,?_⟩
  intro i j u v iu jv
  have uw := ff.output_mem_of_pairMember iu
  have vw := ff.output_mem_of_pairMember jv
  refine (tab.entry_l k).trans ⟨?_,fun pv => ⟨ff.input_mem_of_pairMember iu,
    ff.input_mem_of_pairMember jv,(sat i j).mpr ⟨u,uw,v,vw,iu,jv,(read u uw v vw).mpr pv⟩⟩⟩
  rintro ⟨_,_,val⟩
  obtain_dep ⟨a,_,b,_,ia,jb,ab⟩ := (sat i j).mp val
  have au := ff.1.2 i a u ia iu
  have bv := ff.1.2 j b v jb jv
  exact (read u uw v vw).mp (by rwa [au,bv] at ab)

theoremₛ Dj_host_d.push_square_l
    (onto : ∀ u, M.mem u W → ∃ i, M.mem i D ∧ Rd_entry_d i u f)
    (th : M.mem T H) (read : Dj_read_square_d D f T P) :
    ∃ A, M.mem A H ∧ Dj_on_d W A P := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_push_square_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ dj_push_square_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases f (fun _ => T)), fun _ => D⟩
  have sat u v : φ.denote ρ u v ↔ Dj_push_square_d D f T u v :=
    readₛ dj_push_square_sat_l Z.1 ..
  obtain_dep ⟨A,ah,tab⟩ := h.make_on_l Z wh φ ρ
    (Fin.cases dh (Fin.cases fh (fun _ => th))) sat
  refine ⟨A,ah,?_⟩
  intro u uw v vw
  refine (tab u uw v vw).trans ⟨?_,?_⟩
  · rintro ⟨i,_,j,_,iu,jv,ij⟩
    exact (read.2 i j u v iu jv).mp ij
  · intro uv
    obtain_dep ⟨i,id,iu⟩ := onto u uw
    obtain_dep ⟨j,jd,jv⟩ := onto v vw
    exact ⟨i,id,j,jd,iu,jv,(read.2 i j u v iu jv).mpr uv⟩

end YesMetaZFC.SetTheory.InnerModel
