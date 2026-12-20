import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveStock

/-! # 活动代表的比较与选择

所有传给低层映射的表都在同一等级上形成。见证函数只需属于代表族。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_active_m
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω η B d U W Y P v D f g : M.Domain} {r : Nat} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Dj_active_m k ω η B d U W Y P) (ve : M.mem v η)
  (pool : ∀ f, M.mem f D ↔ Fn0_d v W f ∧ M.mem f h.Ξ)
local_alias "t" => h.toRa_measured_m
include h ve

/-- 低平方上的所有第 m 级二元测试都能送给 j。 -/
theoremₛ binary_l {C : M.Domain → M.Domain → Prop} (good : Ra_binary_d W P h.m C) :
    Dj_matrix_in_d v B C := by
  obtain_dep ⟨F,mf,p,pw,read⟩ := good
  have vw := h.low v ve
  have b := h.toRa_measured_m.base_l Z
  obtain_dep ⟨Q,qw,sq⟩ := ja_prod_l k b.closed vw vw
  obtainₛ A,cut := ⟪q ∈ Q | Ra_pos_d(W,F,p,q)⟫
  refine ⟨A,h.degree.low_l h.succ.predecessor_mem ve qw (.inr fun q hq => (sq q).mp hq)
    mf ⟨p,pw,cut⟩,fun i iv j jv => ?_⟩
  have val q (pair : KPair_d M q i j) : M.mem q A ↔ C i j := by
    have qq := (sq q).mpr ⟨i,iv,j,jv,pair⟩
    exact ((cut q).trans (and_iff_right qq)).trans (read (b.trans Q qw q qq) pair)
  obtain_dep ⟨q,pair⟩ := I.total i j
  exact ⟨fun ⟨_,tag,ok⟩ => (val _ tag).mp ok,fun ok => ⟨q,pair,(val q pair).mpr ok⟩⟩

include pool

omit ve in
theoremₛ inputs_l (f : Fin r → M.Domain) (fd : ∀ j, M.mem (f j) D) :
    ∃ u : Fin r → M.Domain → M.Domain, (∀ j, Ra_calc_d W P h.m (u j)) ∧
      ∀ i, M.mem i v → ∀ j, Rd_entry_d i (u j i) (f j) := by
  obtain_dep ⟨u,cu,read⟩ := h.programs_l Z f fun j => ((pool _).mp (fd j)).2
  refine ⟨u,cu,fun i iv j => ?_⟩
  obtain_dep ⟨y,_,iy⟩ := ((pool _).mp (fd j)).1.2.1 i iv
  exact (read j iy).symm ▸ iy

theoremₛ trace_l (f : Fin r → M.Domain) (fd : ∀ j, M.mem (f j) D) {φ : Formula 1 r}
    (hd : φ.IsDelta0) (hc : φ.FreeClosed) :
    ∃ A, M.mem A B ∧ ∀ i, M.mem i A ↔ M.mem i v ∧ Dj_point_d f φ i := by
  obtain_dep ⟨u,cu,row⟩ := h.inputs_l Z pool f fd
  obtain_dep ⟨A,ab,read⟩ := h.trace_of_l Z ve (h.toRa_measured_m.truth_l Z (h.prev_l Z) u cu hd hc)
  have fn j := ((pool _).mp (fd j)).1
  exact ⟨A,ab,fun i => (read i).trans (and_congr_right fun iv =>
    (dj_point_env_l fn iv (fun j => u j i) (row i iv) φ).symm)⟩

theoremₛ pick_l : Dj_pick_d v W B D := by
  intro r f fd φ hd hc
  obtain_dep ⟨u,cu,row⟩ := h.inputs_l Z pool f fd
  obtain ⟨dec,g,cg,choose⟩ := h.toRa_measured_m.pick_l Z (h.prev_l Z) u cu hd hc
  obtain_dep ⟨A,ab,read⟩ := h.trace_of_l Z ve dec
  obtain_dep ⟨l,ld,val⟩ := h.realize_l Z ve pool cg
  refine ⟨A,l,ab,ld,?_,?_⟩
  · intro i
    refine (read i).trans (and_congr_right fun iv => ⟨fun yes => ⟨_,row i iv,yes⟩,?_⟩)
    rintro ⟨e,he,yes⟩
    have eq : e = fun j => u j i :=
      funext fun j => (fn0_function_l k ((pool _).mp (fd j)).1).1.2 i _ _ (he j) (row i iv j)
    subst e
    exact yes
  · intro i ia
    obtain ⟨iv,yes⟩ := (read i).mp ia
    let ρ := (⟨fun j => u j i,fun _ => i⟩ : Env M r).push (g i)
    exact ⟨ρ.bound,Fin.cases (val i iv) (row i iv),
      choose i ((h.toRa_measured_m.base_l Z).trans _ (h.low v ve) _ iv) yes⟩

/-- 两个代表的实参可以独立变化。 -/
theoremₛ matrix_l (fd : M.mem f D) (gd : M.mem g D)
    {C : M.Domain → M.Domain → Prop} {φ : Formula 1 3} (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (read : ∀ ρ : Env M 3, Formula.satisfies ρ φ ↔ C (ρ.bound 1) (ρ.bound 0)) :
    Dj_matrix_in_d v B (Dj_apply_d f g C) := by
  obtain_dep ⟨u,cu,row⟩ := h.inputs_l Z pool (Fin.cases f (fun _ : Fin 1 => g)) (Fin.cases fd (fun _ => gd))
  have test : Ra_binary_d W P h.m (fun x y => C (u 0 x) (u 1 y)) :=
    h.toRa_measured_m.bind_l Z (h.prev_l Z) fun _ _ a b => (a.comp_l Z t (cu 0)).bounded_l Z t
      (b.comp_l Z t (cu 1)) t.index hd hc (fun _ => C) read
  obtain_dep ⟨A,ab,table⟩ := h.binary_l Z ve test
  exact ⟨A,ab,fun i iv j jv => (table i iv j jv).trans
    (dj_apply_iff_l ((pool f).mp fd).1 ((pool g).mp gd).1 (row i iv 0) (row j jv 1) C).symm⟩

end YesMetaZFC.SetTheory.InnerModel.Dj_active_m
