import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWindow
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSpan

/-! # 在同一个 K 反射层中识别下降链允许的函数

在后继基数 τ 以下，K 中遗传小的每个集合都可从短鼠模型的一个初段
和 τ 以下的层号构造。把这个描述和整张初段表同时反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain} (C : M.Models ZFC)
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
variable {t d V L P F : D.Domain} {a S : M.Domain}

structure Dj_window_model_d (p : M.Models KP) (ω τ P F V d L : M.Domain) : Prop where
  model : Smem_d (kp_pair_l p) d V L
  trans : M.TransitiveSet V
  native : (smdl_structure_l (kp_pair_l p) (R := L) model.1.2.1).Models KP
  contains : M.mem τ V ∧ M.mem P V ∧ M.mem F V
  subsets : ∀ y, M.MemberSubset y F → M.mem y V
  basis : Dj_basis_d p ω τ P
  height : M.IsLimitOrdinal τ
  rows : ∀ x, M.mem x F → Dj_built_d p ω τ P x
  layers : Lr_reflect_d (dj_basis_layers_m (.newest : Term 3) (.bound 1) (.bound 2)) V
  bounds : Lr_reflect_d (dj_built_m (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)) V

theoremₛ dj_window_model_l {v} (wv : M.mem ω v.val) (cv : D.IsCardinal J v)
    (next : D.IsHartogsNumber J t v) (hh : H_d J t F) :
    ∃ P V d L : D.Domain, Dj_window_model_d l o t P F V d L := by
  have ho := dj_core_omega_l Z hw
  have inf : D.IsInfiniteCardinal J o v := ⟨cv,ZF.exists_inclusionInjection W J (cv.1.transitive _ wv)⟩
  have lt := (ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) ho inf next).isLimitOrdinal
  obtain_dep ⟨P,basis⟩ := dj_basis_exists_l (dj_core_zfc_l C hw) ho next.1
  obtainₛ A,pair := ⟪{t,P}⟫ via W
  obtainₛ U,add := ⟪A ∪ {F}⟫ via W
  let q : Lr_formula := ⟨3,dj_basis_layers_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩
  let r : Lr_formula := ⟨4,dj_built_m .newest (.bound 1) (.bound 2) (.bound 3),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨V,d,L,m,uv,tv,closed,mdl,_,refl⟩ := dj_hull_layer_l C hw U [q,r]
  have av x hx := tv U uv x ((add x).mpr (.inl hx))
  have fv := tv U uv F ((add F).mpr (.inr rfl))
  refine ⟨P,V,d,L,m,tv,mdl,⟨av t ((pair t).mpr (.inl rfl)),av P ((pair P).mpr (.inr rfl)),fv⟩,
    closed F fv,basis,lt,?_,refl q (List.mem_cons_self ..),
    refl r (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  intro x xf
  obtain_dep ⟨i,S,T,a,Y,it,_,_,front,tc,at',level,xy,_⟩ :=
    (dj_core_internal_l Z hw ho x).condense_l (dj_core_zfc_l C hw) ho inf next ((hh x).mp xf)
  exact ⟨i,it,a,at',S,T,Y,front,fun s ss => (basis s).mpr
    ((front s ss).1.mono_l (next.1.transitive i it)),tc,level,xy⟩

end YesMetaZFC.SetTheory.InnerModel
