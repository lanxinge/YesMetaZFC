import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowModel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullInclusion

/-! # 同时容纳初段表和外部给定代表列的可数壳链

每一壳含有 ν 及其所有成员。第 n 个代表进入第 n+1 壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ τ G T W₀ W₁ i j X Y Z₀ C₀ B Q U f g N : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {t P F V d S v : D.Domain} (w : Dj_window_model_d l o t P F V d S)
  (inf : D.IsInfiniteCardinal J o v) (vt : D.mem v t)
  (fn : Fn0_d ω F.val G)

structure Dj_window_chain_d (p : M.Models KP) (ω ν τ P d V S G W : M.Domain) : Prop where
  graph : ∃ A, M.IsSetFunctionFromTo (kp_pair_l p) W ω A
  increasing : Cc_increasing_d (kp_pair_l p) W
  stage : ∀ ⦃n X⦄, Rd_entry_d n X W → Dj_inner_hull_d p ω ν d V S X
  base : ∀ ⦃n X⦄, Rd_entry_d n X W →
    M.MemberSubset ν X ∧ M.mem ν X ∧ M.mem τ X ∧ M.mem P X
  rows : ∀ ⦃i j f X⦄, M.SuccessorOf j i → Rd_entry_d i f G → Rd_entry_d j X W → M.mem f X

include w inf vt fn in
theoremₛ Dj_window_model_d.chain_l :
    ∃ T, Dj_window_chain_d k ω v.val t.val P.val d.val V.val S.val G T := by
  have ho := dj_core_omega_l Z hw
  have im := dj_core_inner_l Z ω
  obtainₛ A,va := ⟪v ∪ {v}⟫ via W
  obtainₛ R,ar := ⟪A ∪ {t}⟫ via W
  obtainₛ Q,rq := ⟪R ∪ {P}⟫ via W
  obtain ⟨tv,pv,fv⟩ := w.contains
  have vv := w.trans t tv v vt
  have av : D.MemberSubset A V := fun x h => ((va x).mp h).elim (w.trans v vv x) (fun eq => eq.symm ▸ vv)
  have rv : D.MemberSubset R V := fun x h => ((ar x).mp h).elim (av x) (fun eq => eq.symm ▸ tv)
  have qv : D.MemberSubset Q V := fun x h => ((rq x).mp h).elim (rv x) (fun eq => eq.symm ▸ pv)
  have sm := ZF.infinite_insert_l J W ho inf (ZF.infinite_insert_l J W ho inf
    (ZF.infinite_insert_l J W ho inf (ZF.exists_inclusionInjection W J (fun _ h => h)) va) ar) rq
  obtain_dep ⟨X,hx,qx⟩ := dj_inner_hull_l C hw inf w.model qv sm
  have sub := KP.kp_sub_image_l e im.full (w.trans F fv)
  obtain_dep ⟨T,L,g,inc,all,⟨n,zero,nx⟩,step⟩ :=
    dj_inner_chain_l C hw inf w.model w.subsets hx (fn.mono_target_l sub)
  refine ⟨T,⟨L,g⟩,inc,fun _ _ e' => all _ (g.output_mem_of_pairMember e'),?_,?_⟩
  · intro i Y iy
    have xy : M.MemberSubset X Y := by
      have ord := hw.isOrdinal k
      rcases ord.compare_eq_l Z.1 (g.input_mem_of_pairMember nx) (g.input_mem_of_pairMember iy) with rfl | ni | in'
      · obtain rfl := g.1.2 _ _ _ nx iy
        exact fun _ h => h
      · exact inc n i X Y ni nx iy
      · exact (zero i in').elim
    have q (x : D.Domain) (xq : D.mem x Q) := xy x.val (qx x.val xq)
    have r x xr := q x ((rq x).mpr (.inl xr))
    have a x xa := r x ((ar x).mpr (.inl xa))
    exact ⟨fun z zv => a ⟨z,v.property.transitive_l Z zv⟩ ((va _).mpr (.inl zv)),
      a v ((va _).mpr (.inr rfl)),r t ((ar _).mpr (.inr rfl)),q P ((rq _).mpr (.inr rfl))⟩
  intro i j f Y s edge jy
  obtain_dep ⟨B,_,ib⟩ := g.2.2 i (fn.bound_l edge).1
  exact (step i j B Y s ib jy).1 f edge

end YesMetaZFC.SetTheory.InnerModel
