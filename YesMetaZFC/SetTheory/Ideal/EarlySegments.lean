import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! # 初段由更早编号给出的集合

把每个初段的候选编号视为回归关系。压低引理给出一条在无界多初段上与目标一致的集合。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {ω δ S U P e x : M.Domain}

variable (a : Extensional M) in
set_predicate Oc_early_d / oc_early_m (P e κ x) in M using a :=
  ⟪∃ y ∈ P, ∃ i ∈ κ, rd_entry0_sat_l(y,i,e) ∧ ∀ z ∈ κ, z ∈ x ↔ z ∈ y⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Oc_slice_d.early_l {A} (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (stat : Oc_stationary_d δ S) (u : Oc_slice_d δ S U)
    (num : M.IsSetInjectionFromTo I e P δ) (sub : ∀ y, M.mem y P → M.MemberSubset y δ)
    (xd : M.MemberSubset x δ) (au : M.mem A U) (early : ∀ κ, M.mem κ A → Oc_early_d P e κ x) :
    M.mem x P := by
  obtainₛ f, _rel, read := ⟪κ,i ∈ δ | ∃ y ∈ P, rd_entry0_sat_l(y,i,e) ∧
    ∀ z ∈ κ, z ∈ x ↔ z ∈ y⟫ using I
  obtain_dep ⟨i,T,_,st,_,row⟩ := u.press_l C hw wd reg stat au (f := f) (by
    intro κ ka
    obtain_dep ⟨y,yp,i,ik,yi,same⟩ := early κ ka
    have kd := ((u A).mp au).1 κ ka
    exact ⟨i,ik,(read κ i).mpr ⟨kd,num.1.output_mem_of_pairMember yi,y,yp,yi,same⟩⟩)
  obtain_dep ⟨κ,kt,_⟩ := st.2 δ (oc_self_club_l reg.isLimitOrdinal)
  obtain_dep ⟨_,_,y,yp,yi,_⟩ := (read κ i).mp (row κ kt)
  have same z (zd : M.mem z δ) : M.mem z x ↔ M.mem z y := by
    obtain_dep ⟨D,cd,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal zd
    obtain_dep ⟨b,bt,bd⟩ := st.2 D cd
    obtain_dep ⟨_,_,w,_,wi,part⟩ := (read b i).mp (row b bt)
    obtain rfl := num.2 w y i wi yi
    exact part z ((tail b).mp bd).2
  have eq := Z.1.eq_of_same_members x y (fun z => ⟨fun zx => (same z (xd z zx)).mp zx,
    fun zy => (same z (sub y yp z zy)).mpr zy⟩)
  exact eq.symm ▸ yp

end YesMetaZFC.SetTheory.Ideal
