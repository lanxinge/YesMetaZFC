import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.Tactic.Witness

/-! # 正有限规则的推导秩

一条规则只用一个有限前提表。用所有闭关系的交构造可取得的推导秩，
不会将背景模型的内部自然数当成外部标准数。校验一份推导只须读出
列明的前提集，不需要持有载体的幂集。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω S H R C i : M.Domain} {P : M.Domain → M.Domain → Prop}

/-- P x D 表示用 D 中的前提一步得到 x。 -/
def Fc_rank_d (ω S H R : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  (∀ x, M.mem x S → ∃ i, M.mem i ω ∧ Rd_entry_d x i R) ∧
  ∀ x, M.mem x S → ∀ i, M.mem i ω → Rd_entry_d x i R →
    ∃ D, M.mem D H ∧ M.MemberSubset D S ∧
      (∀ y, M.mem y D → ∃ j, M.mem j i ∧ Rd_entry_d y j R) ∧ P x D

def Fc_compact_d (M : Structure.{u}) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∀ x C, P x C → ∃ s : List M.Domain, (∀ y ∈ s, M.mem y C) ∧
    ∀ D, (∀ y ∈ s, M.mem y D) → P x D

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z hw

/-- 具有推导秩的元素属于每个对相应规则封闭的集合。 -/
theoremₛ Fc_rank_d.sound_l (h : Fc_rank_d ω S H R P)
    (cl : ∀ x D, M.mem x S → M.MemberSubset D C → P x D → M.mem x C) : M.MemberSubset S C := by
  obtainₛ B,read := ⟪i ∈ ω | ∃ x ∈ S, rd_entry0_sat_l(x,i,R) ∧ x ∉ C⟫
  intro x xs
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨i,iw,xi⟩ := h.1 x xs
  obtain_dep ⟨m,mb,min⟩ := KP.mem_minimal_exists_d k ⟨i,(read i).mpr ⟨iw,x,xs,xi,out⟩⟩
  obtain_dep ⟨mw,y,ys,ym,bad⟩ := (read m).mp mb
  obtain_dep ⟨D,_,ds,less,step⟩ := h.2 _ ys _ mw ym
  apply bad (cl y D ys _ step)
  intro z zd
  obtain_dep ⟨j,jm,zj⟩ := less z zd
  exact Classical.byContradiction fun no =>
    min j ((read j).mpr ⟨hw.transitive k m mw j jm,z,ds z zd,zj,no⟩) jm

/-- 一次规则的有限张实参可以统一放在同一严格较低的区间内。 -/
private theoremₛ fc_rank_bound_l (s : List M.Domain)
    (all : ∀ y ∈ s, ∃ i, M.mem i ω ∧ Rd_entry_d y i R) :
    ∃ i, M.mem i ω ∧ ∀ y ∈ s, ∃ j, M.mem j i ∧ Rd_entry_d y j R := by
  induction s with
  | nil =>
    obtain_dep ⟨z,_,zw⟩ := hw.1.1
    exact ⟨z,zw,fun y h => (List.not_mem_nil h).elim⟩
  | cons x s ih =>
    obtain_dep ⟨i,iw,xi⟩ := all x (List.mem_cons_self ..)
    obtain_dep ⟨j,jw,old⟩ := ih fun y hy => all y (List.mem_cons_of_mem _ hy)
    have next : ∃ m, M.mem m ω ∧ M.mem i m ∧ M.MemberSubset j m := by
      obtain_dep ⟨m,im,mw⟩ := hw.1.2 i iw
      rcases (hw.isOrdinal k).compare_eq_l Z.1 iw jw with rfl | lt | gt
      · exact ⟨m,mw,im.predecessor_mem,fun _ h => (im _).mpr (.inl h)⟩
      · exact ⟨j,jw,lt,fun _ h => h⟩
      · exact ⟨m,mw,im.predecessor_mem,fun _ h =>
          (im _).mpr (.inl ((hw.members_areOrdinals k i iw).transitive j gt _ h))⟩
    obtain_dep ⟨m,mw,im,jm⟩ := next
    refine ⟨m,mw,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ys
    · exact ⟨i,im,xi⟩
    · obtain_dep ⟨l,lj,yl⟩ := old _ ys
      exact ⟨l,jm _ lj,yl⟩

theoremₛ fc_rank_l {n} (φ : BinarySchema n) (ρ : Env M n) (P : M.Domain → M.Domain → Prop)
    (hφ : ∀ x D, φ.denote ρ x D ↔ P x D) (finite : Fc_compact_d M P)
    (least : ∀ C, M.MemberSubset C S →
      (∀ x, M.mem x S → P x C → M.mem x C) → M.MemberSubset S C) :
    ∃ H R, Fc_rank_d ω S H R P := by
  obtainₛ H,pow := ⟪𝒫(S)⟫
  obtainₛ B,join := ⟪S ∪ ω⟫
  obtainₛ E,un := ⟪S ∪ H⟫
  obtainₛ G,_grel,rule := ⟪x,D ∈ E | hφ(x,D)⟫ using I
  have test {x D} (xs : M.mem x S) (dh : M.mem D H) : Rd_entry_d x D G ↔ P x D :=
    (rule x D).trans ⟨fun v => v.2.2,fun t => ⟨(un x).mpr (.inl xs),(un D).mpr (.inr dh),t⟩⟩
  let Closed (Q : M.Domain) := ∀ x, M.mem x S → ∀ i, M.mem i ω → ∀ D, M.mem D H →
    (∀ y, M.mem y D → ∃ j, M.mem j i ∧ Rd_entry_d y j Q) → Rd_entry_d x D G → Rd_entry_d x i Q
  obtainₛ R,_rel,read := ⟪x,i ∈ B | x ∈ S ∧ i ∈ ω ∧
    ∀ Q, (∀ u ∈ S, ∀ m ∈ ω, ∀ D ∈ H,
      (∀ y ∈ D, ∃ j ∈ m, rd_entry0_sat_l(y,j,Q)) → rd_entry0_sat_l(u,D,G) → rd_entry0_sat_l(u,m,Q)) →
      rd_entry0_sat_l(x,i,Q)⟫ using I
  have put {x i} (xs : M.mem x S) (iw : M.mem i ω) (h : ∀ Q, Closed Q → Rd_entry_d x i Q) :=
    (read x i).mpr ⟨(join x).mpr (.inl xs),(join i).mpr (.inr iw),xs,iw,h⟩
  have closed : Closed R := by
    intro x xs i iw D dh low step
    refine put xs iw fun Q q => q x xs i iw D dh ?_ step
    intro y yd
    obtain_dep ⟨j,ji,yj⟩ := low y yd
    exact ⟨j,ji,((read _ _).mp yj).2.2.2.2 Q q⟩
  obtainₛ C,seen := ⟪x ∈ S | ∃ i ∈ ω, rd_entry0_sat_l(x,i,R)⟫
  have cs : M.MemberSubset C S := fun _ h => ((seen _).mp h).1
  have sc : M.MemberSubset S C := by
    apply least C cs
    intro x xs step
    obtain_dep ⟨s,inside,run⟩ := finite x C step
    obtain_dep ⟨i,iw,less⟩ := fc_rank_bound_l Z hw s (R := R)
      (fun y hy => ((seen y).mp (inside y hy)).2)
    obtainₛ D,cut := ⟪y ∈ C | ∃ j ∈ i, rd_entry0_sat_l(y,j,R)⟫
    have dh := (pow D).mpr fun _ a => cs _ ((cut _).mp a).1
    exact (seen _).mpr ⟨xs,i,iw,closed x xs i iw D dh (fun _ a => ((cut _).mp a).2)
      ((test xs dh).mpr (run D fun y hy => (cut y).mpr ⟨inside _ hy,less _ hy⟩))⟩
  refine ⟨H,R,fun x xs => ((seen x).mp (sc x xs)).2,?_⟩
  -- 从最小闭关系中只保留有一步解释的行，所得关系仍然封闭。
  obtainₛ Q,_qrel,val := ⟪x,i ∈ B | rd_entry0_sat_l(x,i,R) ∧
    ∃ D ∈ H, (∀ y ∈ D, ∃ j ∈ i, rd_entry0_sat_l(y,j,R)) ∧ rd_entry0_sat_l(x,D,G)⟫ using I
  have cq : Closed Q := by
    intro x xs i iw D dh low step
    have lift y (yd : M.mem y D) : ∃ j, M.mem j i ∧ Rd_entry_d y j R := by
      obtain_dep ⟨j,ji,yj⟩ := low y yd
      exact ⟨j,ji,((val _ _).mp yj).2.2.1⟩
    exact (val x i).mpr ⟨(join _).mpr (.inl xs),(join _).mpr (.inr iw),closed x xs i iw D dh lift step,
      D,dh,lift,step⟩
  intro x xs i _ xi
  obtain_dep ⟨_,_,_,D,dh,step⟩ := (val x i).mp (((read _ _).mp xi).2.2.2.2 Q cq)
  exact ⟨D,dh,(pow D).mp dh,step.1,(test xs dh).mp step.2⟩

end YesMetaZFC.SetTheory
