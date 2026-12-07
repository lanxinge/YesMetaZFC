import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalHeight

/-! # 内部项值的序数截口及其一阶证书 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable (I : kpair_convention_l.Interpretation M)

/-- 直接读取实际公式、输出槽和有限参数列，允许背景内部的全部有限长度。 -/
set_predicate Et_seed_eval_d / et_seed_eval_m (ω c X u V x) in M using I :=
  ⟪∃ a i n s l F r, Sformula_d(ω,a,l,F,r) ∧ i ∈ ω ∧ n ∈ ω ∧
    fn0_sat_l(n,V,s) ∧ wsk_value_sat_l(ω,c,X,u,a,i,s,x)⟫

variable (z : M.Models ZF)
local_alias "K" => ZF.modelsKP z
local_alias "J" => kp_pair_l (ZF.modelsKP z)

/-- 短项图和原始商共用的源结构及递增不可分辨元枚举。 -/
set_predicate Ep_window_source_d / ep_window_source_m (ω c X B κ e H R) in M using J, z.1 :=
  ⟪Smem_d(c,X,R) ∧ Formula.satisfies_isTransitive_iff(X) ∧ B ∈ X ∧ B ⊆ X ∧ H ⊆ X ∧ H ⊆ κ ∧
    Formula.satisfies_isBijectionFromTo_iff(e,κ,H) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(e,κ) ∧
    mc_indiscernible_sat_l(ω,c,X,B,B,H)⟫

theorem Et_flat_d.seed_eval_l {ω c X u V C T S D f x : M.Domain}
    (flat : Et_flat_d J ω c X u V C T S D f) :
    Et_seed_eval_d J ω c X u V x ↔ ∃ t, Rd_entry_d t x f := by
  constructor
  · rintro ⟨a,i,n,s,l,F,r,ha,hi,hn,hs,hx⟩
    obtain_dep ⟨k,ak⟩ := (kp_pair_l K).total a i
    obtain_dep ⟨t,kt⟩ := (kp_pair_l K).total k s
    have hk := (flat.labels k).mpr ⟨a,(flat.codes a).mpr ⟨l,F,r,ha⟩,i,hi,ak⟩
    have ht := (flat.domain t).mpr ⟨k,hk,s,(flat.params s).mpr ⟨n,hn,fn0_function_l K hs⟩,kt⟩
    exact ⟨t,(flat.values t x).mpr ⟨ht,a,i,k,s,ak,kt,hx⟩⟩
  · rintro ⟨t,tx⟩
    obtain_dep ⟨ht,w⟩ := (flat.values t x).mp tx
    obtain_dep ⟨k,hk,s,hs,kt⟩ := (flat.domain t).mp ht
    obtain_dep ⟨a,ha,i,hi,ak⟩ := (flat.labels k).mp hk
    obtain_dep ⟨l,F,r,hf⟩ := (flat.codes a).mp ha
    obtain_dep ⟨n,hn,sf⟩ := (flat.params s).mp hs
    exact_pack ⟨a,i,n,s,l,F,r,hf,hi,hn,fn0_of_function_l K sf,(wsk_choice_decode_l J ak kt).mp w⟩

/-- 在每个非零极限初段内，较早生成元下方的全部序数项值沿同一序数图满射到
    坍塌点以下。这是一阶陈述，整个图可由 Łoś 搬运到原始超幂。 -/
set_predicate Ep_ordinal_windows_d / ep_ordinal_windows_m (ω c X B u δ e j) in M using J, z.1 :=
  ⟪∀ β ∈ δ, Formula.satisfies_isLimitOrdinal_iff(β) → ∃ V,
    (∀ y, y ∈ V ↔ y ∈ B ∨ ∃ i ∈ β, rd_entry0_sat_l(i,y,e)) ∧
    ∀ i ∈ β, ∀ a, rd_entry0_sat_l(i,a,j) → ∃ b P h,
      rd_entry0_sat_l(i,b,e) ∧ (∀ x, x ∈ P ↔ x ∈ b ∧ et_seed_eval_sat_l(ω,c,X,u,V,x)) ∧
      Formula.satisfies_isBijectionFromTo_iff(h,P,a) ∧
      (∀ x y ξ ζ, rd_entry0_sat_l(x,ξ,h) → rd_entry0_sat_l(y,ζ,h) → (x ∈ y ↔ ξ ∈ ζ))⟫

/-- 直接限制原坍塌图；项取值的截口来自 SH30 的同一内部项域。 -/
theorem ep_ordinal_windows_l {ω κ δ e c X B u C T O E g j L : M.Domain}
    (od : M.IsOrdinal δ) (sub : M.MemberSubset δ κ) (inc : M.IsIncreasingOrdinalSequence J e κ)
    (res : M.IsRestrictionOf J E e δ) (gb : M.IsSetBijectionFromTo J g O δ)
    (gm : ∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b))
    (js : ∀ i a, Rd_entry_d i a j ↔ ∃ b, Rd_entry_d i b E ∧ Rd_entry_d b a g)
    (jb : M.IsSetBijectionFromTo J j δ L)
    (short : ∀ β b, M.IsLimitOrdinal β → Rd_entry_d β b E → ∃ L' V' P' D' f' E',
      Bp_initial_d J e β L' ∧ M.IsSetBijectionFromTo J E' β L' ∧
      (∀ x, M.mem x V' ↔ M.mem x B ∨ M.mem x L') ∧ Et_flat_d J ω c X u V' C T P' D' f' ∧
      ∀ x, (M.IsOrdinal x ∧ ∃ t, Rd_entry_d t x f') ↔ M.mem x O ∧ M.mem x b) :
    Ep_ordinal_windows_d z ω c X B u δ e j := by
  intro β βδ bl
  obtain_dep ⟨a,_,βa⟩ := jb.1.1.2.2 β βδ
  obtain_dep ⟨d,βd,da⟩ := (js β a).mp βa
  obtain_dep ⟨L',V,P',D',f',E',init,ev,seeds,flat,cut⟩ := short β d bl βd
  refine ⟨V,fun y => (seeds y).trans (or_congr Iff.rfl (init y)),?_⟩
  intro i iβ a ia
  obtain_dep ⟨b,ib,ba⟩ := (js i a).mp ia
  have ie := ((res.2 i b).mp ib).2
  have βe := ((res.2 β d).mp βd).2
  have bd := inc.2 i (sub i (od.transitive β βδ i iβ)) β (sub β βδ) iβ b d ie βe
  have bOrd := inc.1.2 i (sub i (od.transitive β βδ i iβ)) b ie
  have dOrd := inc.1.2 β (sub β βδ) d βe
  obtain_dep ⟨P,ps⟩ := KP.intersection_exists_d K O b
  obtain_dep ⟨h,hs⟩ := ZF.exists_restriction z J g P
  have hf := hs.isSetFunctionFromTo gb.1.1 (fun y hy => ((ps y).mp hy).1)
  have hr : M.IsSetFunctionFromTo J h P a := ⟨hf.1,hf.2.1,fun y hy => (hf.2.2 y hy).imp fun ξ hξ =>
    ⟨(gm y b ξ a ((hs.2 y ξ).mp hξ.2).2 ba).mp ((ps y).mp hy).2,hξ.2⟩⟩
  have hb : M.IsSetBijectionFromTo J h P a := ⟨⟨hr,fun y v ξ hy hv =>
    gb.1.2 y v ξ ((hs.2 y ξ).mp hy).2 ((hs.2 v ξ).mp hv).2⟩,fun ξ hξ => by
      obtain_dep ⟨y,hy,yξ⟩ := gb.2 ξ (od.transitive a (gb.1.1.output_mem_of_pairMember ba) ξ hξ)
      have q := (ps y).mpr ⟨hy,(gm y b ξ a yξ ba).mpr hξ⟩
      exact ⟨y,q,(hs.2 y ξ).mpr ⟨q,yξ⟩⟩⟩
  refine_pack ⟨b,P,h,ie,fun x => ?_,hb,fun x y ξ ζ hx hy => gm x y ξ ζ ((hs.2 x ξ).mp hx).2 ((hs.2 y ζ).mp hy).2⟩
  have seed := Et_flat_d.seed_eval_l z flat (x := x)
  refine (ps x).trans ⟨?_,?_⟩
  · rintro ⟨xO,xb⟩
    exact ⟨xb,seed.mpr ((cut x).mpr ⟨xO,dOrd.transitive b bd x xb⟩).2⟩
  · rintro ⟨xb,ev⟩
    exact ⟨((cut x).mp ⟨bOrd.mem xb,seed.mp ev⟩).1,xb⟩

end YesMetaZFC.SetTheory.Internal
