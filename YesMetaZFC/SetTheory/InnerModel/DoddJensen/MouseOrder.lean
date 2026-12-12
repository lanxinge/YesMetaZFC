import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKeyOrder
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! # 与比较阶段无关的鼠模型顺序

把鼠模型编码为临界点、载体和测度迹的三元组。一个实际集合中的全部鼠模型
可用同一个更大的正则基数比较，所得字典顺序由同步尾迭代保持。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_mouse_code_d / dj_mouse_code_m (ω s) in M using k, k.1 :=
  ⟪∃ D X U, Rd_triple_d(s,D,X,U) ∧ Dj_mouse1_d(ω,D,X,U)⟫

variable (k : M.Models KP) in
set_predicate Dj_compare_stage_d / dj_compare_stage_m (ω κ F) in M using k, k.1, (kp_pair_l k) :=
  ⟪ω ∈ κ ∧ Formula.satisfies_isRegularCardinal_iff(κ) ∧ Oc_club_filter_d(κ,F)⟫

variable (k : M.Models KP) in
set_predicate Dj_mouse_key_d / dj_mouse_key_m (ω κ F s x) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ D X U, Rd_triple_d(s,D,X,U) ∧ Dj_mouse1_d(ω,D,X,U) ∧
    (∃ μ ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(X,μ)) ∧
    ∃ a ρ p, Rd_triple_d(x,a,ρ,p) ∧ Dj_key_d(ω,κ,F,D,X,U,a,ρ,p)⟫

variable (k : M.Models KP) in
set_predicate Dj_mouse_lt_d / dj_mouse_lt_m (ω s t) in M using k, k.1 :=
  ⟪∃ κ F x y, Dj_compare_stage_d(ω,κ,F) ∧ Dj_mouse_key_d(ω,κ,F,s,x) ∧ Dj_mouse_key_d(ω,κ,F,t,y) ∧
    Dj_tuple_lt_d(x,y)⟫

theorem Dj_mouse_key_d.tuple_l {k : M.Models KP} {ω κ F s x : M.Domain}
    (m : Dj_mouse_key_d k ω κ F s x) : Dj_key_tuple_d k ω x := by
  obtain_dep ⟨D,X,U,_,mouse,_,a,ρ,p,code,h⟩ := m
  obtain_dep ⟨oa,fin,ord,_,_,_,_,_,_,_,_,_,_,_,_,_,std,_⟩ := h
  have st := dj_stage0_iff_l.mp mouse.1
  exact ⟨a,ρ,p,code,oa,st.ordinal.mem std.1.1,fin,ord⟩

theorem Dj_mouse_key_d.unique_l (Z : M.Models ZF) {ω κ F s x y : M.Domain}
    (mx : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F s x) (my : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F s y) : x = y := by
  obtain_dep ⟨D,X,U,sx,_,_,a,ρ,p,tx,kx⟩ := mx
  obtain_dep ⟨E,Y,V,sy,_,_,b,σ,q,ty,ky⟩ := my
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l sx sy
  obtain ⟨rfl,rfl,rfl⟩ := kx.unique_l Z ky
  balance [rd_fun_unique_l, rd_triple_value_l, Z.1]

theorem Dj_mouse_key_d.injective_l (Z : M.Models ZF) {ω κ F s t x : M.Domain}
    (hw : M.IsOmega ω) (mx : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F s x)
    (my : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F t x) : s = t := by
  obtain_dep ⟨D,X,U,sx,m,_,a,ρ,p,tx,kx⟩ := mx
  obtain_dep ⟨E,Y,V,sy,n,_,b,σ,q,ty,ky⟩ := my
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tx ty
  obtain ⟨rfl,rfl,rfl⟩ := dj_key_injective_l Z hw m.2.2.1 n.2.2.1 kx ky
  balance [rd_fun_unique_l, rd_triple_value_l, Z.1]

private theorem dj_mouse_key_lt_stable_l (Z : M.Models ZF) {ω ℓ κ F P s t x y x' y' : M.Domain}
    (ℓκ : M.mem ℓ κ) (sx : Dj_mouse_key_d (ZF.modelsKP Z) ω ℓ F s x) (ty : Dj_mouse_key_d (ZF.modelsKP Z) ω ℓ F t y)
    (sx' : Dj_mouse_key_d (ZF.modelsKP Z) ω κ P s x') (ty' : Dj_mouse_key_d (ZF.modelsKP Z) ω κ P t y') :
    Dj_tuple_lt_d x y ↔ Dj_tuple_lt_d x' y' := by
  obtain_dep ⟨D,X,U,h,_,_,a,ρ,p,w,k⟩ := sx
  obtain_dep ⟨E,Y,V,h',_,_,b,σ,q,v,k'⟩ := ty
  obtain_dep ⟨D',X',U',h₁,_,_,a',ρ',p',w',k₁⟩ := sx'
  obtain_dep ⟨E',Y',V',h₂,_,_,b',σ',q',v',k₂⟩ := ty'
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l h h₁
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l h' h₂
  exact (dj_tuple_lt_read_l w v).trans ((dj_key_lt_stable_l Z ℓκ k k' k₁ k₂).trans (dj_tuple_lt_read_l w' v').symm)

/-- 任取一个合格的共同阶段即可读取全局比较。 -/
theorem dj_mouse_lt_iff_l (Z : M.Models ZF) {ω κ F s t x y : M.Domain}
    (stage : Dj_compare_stage_d (ZF.modelsKP Z) ω κ F)
    (sx : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F s x) (ty : Dj_mouse_key_d (ZF.modelsKP Z) ω κ F t y) :
    Dj_mouse_lt_d (ZF.modelsKP Z) ω s t ↔ Dj_tuple_lt_d x y := by
  refine ⟨?_,fun h => ⟨κ,F,x,y,stage,sx,ty,h⟩⟩
  rintro ⟨ℓ,P,u,v,r,su,tv,h⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) r.2.1.isCardinal.1 stage.2.1.isCardinal.1 with e | lt | gt
  · subst ℓ
    have eq := Z.1.eq_of_same_members P F (fun A => (r.2.2 A).trans (stage.2.2 A).symm)
    subst P
    obtain rfl := sx.unique_l Z su
    obtain rfl := ty.unique_l Z tv
    exact h
  · balance [Iff.mp _ h, dj_mouse_key_lt_stable_l]
  · balance [Iff.mpr _ h, dj_mouse_key_lt_stable_l]

/-- 任何实际鼠模型集合都能在同一更高的正则基数上比较。 -/
theorem dj_family_comparison_l (Z : M.Models ZFC) {ω δ C : M.Domain} (hw : M.IsOmega ω) (od : M.IsOrdinal δ)
    (fam : ∀ s, M.mem s C → Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω s) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ κ F, M.mem δ κ ∧ Dj_compare_stage_d k ω κ F ∧ ∀ s, M.mem s C → ∃ x, Dj_mouse_key_d k ω κ F s x := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨T,tr,cT⟩ := KPi.transitive_cover_l (ZF.models_kpi_l z) C
  obtain_dep ⟨ν,cardν⟩ := ZFC.cardinal_rep_l I Z T
  obtain_dep ⟨A,hA⟩ := KP.exists_pair k ν ω
  obtain_dep ⟨B,hB⟩ := KP.exists_insert k A δ
  obtain_dep ⟨η,hη⟩ := KP.exists_union k B
  have oω := hw.isOrdinal k
  have oη := Structure.IsOrdinal.of_union k hη (fun x hx => by
    rcases (hB x).mp hx with hxA | rfl
    · exact ((hA x).mp hxA).elim (fun e => e.symm ▸ cardν.1.1) (fun e => e.symm ▸ oω)
    · exact od)
  obtain_dep ⟨μ,cm,ημ⟩ := ZF.exists_cardinalAbove z I oη
  have small x (ox : M.IsOrdinal x) (xB : M.mem x B) : M.mem x μ :=
    ordinal_down_l k ox cm.1 (fun y yx => (hη y).mpr ⟨x,xB,yx⟩) ημ
  have ωμ := small ω oω ((hB ω).mpr (.inl ((hA ω).mpr (.inr rfl))))
  have νμ := small ν cardν.1.1 ((hB ν).mpr (.inl ((hA ν).mpr (.inl rfl))))
  have δμ := small δ od ((hB δ).mpr (.inr rfl))
  obtain_dep ⟨κ,sc,_⟩ := ZF.cardinalSuccessor_existsUnique (predecessor := μ) z I cm.1
  have reg := ZFC.cardinal_succ_regular_l I Z hw ⟨cm,ZF.exists_inclusionInjection z I (cm.1.transitive ω ωμ)⟩ sc
  have ωκ := sc.1.1.transitive μ sc.2.1 ω ωμ
  have νκ := sc.1.1.transitive μ sc.2.1 ν νμ
  obtain_dep ⟨F,hF⟩ := oc_club_filter_exists_l z κ
  obtain_dep ⟨i,fi⟩ := cardν.2.symm z I
  refine ⟨κ,F,sc.1.1.transitive μ sc.2.1 δ δμ,⟨ωκ,reg,hF⟩,?_⟩
  intro s sC
  obtain_dep ⟨D,X,U,x,m⟩ := fam s sC
  have xT := (rd_triple_mem_l x tr (tr C cT s sC)).2.1
  obtain_dep ⟨j,fj⟩ := ZF.exists_inclusionInjection z I (tr X xT)
  have size : M.CardinalLessOrEqual I X ν := ZF.exists_compositionInjection z I fj fi.1
  obtain_dep ⟨a,ρ,p,h⟩ := m.regular_key_l Z hw ωκ reg νκ size hF
  obtain_dep ⟨l,lp⟩ := I.total ρ p
  obtain_dep ⟨r,ar⟩ := I.total a l
  exact ⟨r,D,X,U,x,m,⟨ν,νκ,size⟩,a,ρ,p,⟨l,lp,ar⟩,h⟩

end YesMetaZFC.SetTheory.InnerModel
