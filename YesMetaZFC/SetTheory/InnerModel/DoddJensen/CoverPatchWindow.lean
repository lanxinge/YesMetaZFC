import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchRecovery

/-! # 以旧域为指标的方块

E 内任选一域 D，H 内任一参数 r。把 r 作为从 D 的后继多出来的
一个取值，得到同时登记整个 D 和 r 的内部满射。不要求 r 本身属于 E。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H E Ω D r W : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
include Z

theoremₛ dj_patch_windows_l (E H : M.Domain) :
    ∃ Ω, ∀ W, M.mem W Ω ↔ M.mem W H ∧ ∃ D, M.mem D E ∧
      ∃ f, M.mem f H ∧ Fn0_d D W f ∧ ∀ x, M.mem x W → ∃ i, M.mem i D ∧ Rd_entry_d i x f := by
  obtainₛ Ω,sep := ⟪W ∈ H | ∃ D ∈ E, ∃ f ∈ H,
    fn0_sat_l(D,W,f) ∧ ∀ x ∈ W, ∃ i ∈ D, rd_entry0_sat_l(i,x,f)⟫
  exact ⟨Ω,sep⟩

theoremₛ Dj_host_d.patch_adjoin_l (h : Dj_host_d κ H)
    (eh : M.MemberSubset E H) (cl : Rd_closed_d E) (de : M.mem D E) (rh : M.mem r H) :
    ∃ W, M.mem W H ∧ M.MemberSubset D W ∧ M.mem r W ∧
      ∃ P, M.mem P E ∧ ∃ f, M.mem f H ∧ Fn0_d P W f ∧
        ∀ x, M.mem x W → ∃ i, M.mem i P ∧ Rd_entry_d i x f := by
  obtain_dep ⟨P,pe,add⟩ := rd_insert_closed_l k cl de de
  obtain_dep ⟨W,wh,hit⟩ := rd_insert_closed_l k (h.closed_l Z) (eh D de) rh
  obtain_dep ⟨_,_,oa,lev⟩ := h.2
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (.imp (.mem .newest (.bound 2)) (Formula.extensionalEq (.bound 1) .newest))
      (.imp (Formula.extensionalEq .newest (.bound 2)) (Formula.extensionalEq (.bound 1) (.bound 3)))
    delta0 := deltaₛ .conj (.imp (.mem ..) (.atom ..)) (.imp (.atom ..) (.atom ..)) }
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => r), fun _ => D⟩
  have read x i : φ.denote ρ x i ↔ (M.mem i D → x = i) ∧ (i = D → x = r) := by
    simp only [schema_read, φ, Formula.satisfies_conj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have dw : M.MemberSubset D W := fun i ii => (hit i).mpr (.inl ii)
  have rw := (hit r).mpr (.inr rfl)
  obtain_dep ⟨f,fh,fn,sel⟩ := ja_uniform_l Z oa lev (eh P pe) wh φ ρ
    (Fin.cases (eh D de) (fun _ => rh)) (by
      intro i ip
      rcases (add i).mp ip with id | rfl
      · exact ⟨i,dw _ id,(read i i).mpr ⟨fun _ => rfl,fun e => (KP.mem_irrefl_d k D (e ▸ id)).elim⟩⟩
      · exact ⟨r,rw,(read r _).mpr ⟨fun bad => (KP.mem_irrefl_d k _ bad).elim,fun _ => rfl⟩⟩)
  refine ⟨W,wh,dw,rw,P,pe,f,fh,fn,?_⟩
  intro x xw
  rcases (hit x).mp xw with xd | eq
  · have xp := (add x).mpr (.inl xd)
    obtain_dep ⟨v,_,xv⟩ := (fn0_function_l k fn).2.2 x xp
    exact ⟨x,xp,((read v x).mp (sel x v xv)).1 xd ▸ xv⟩
  · have dp := (add D).mpr (.inr rfl)
    obtain_dep ⟨v,_,dv⟩ := (fn0_function_l k fn).2.2 D dp
    have vx : v = x := (((read v D).mp (sel D v dv)).2 rfl).trans eq.symm
    exact ⟨D,dp,vx ▸ dv⟩

end YesMetaZFC.SetTheory.InnerModel
