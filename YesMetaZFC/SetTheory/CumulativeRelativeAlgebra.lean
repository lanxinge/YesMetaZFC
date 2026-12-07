import YesMetaZFC.SetTheory.CumulativeRelative

/-! # 相对秩层的传递性与唯一性

同一历史的两步方程直接给出传递性；历史比较再使用模型内归纳。只比较载体已经包含的对象，既不将相对幂集
偷换为背景幂集，也不要求载体满足完整 ZF。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

omit hZF in
theorem Vr_d.ordinal_l {Z α V : M.Domain} (h : Vr_d Z α V) (hV : M.mem V Z) : M.IsOrdinal α := by
  obtain_dep ⟨_, _, _, _, cert⟩ := h
  exact (cert V hV).1

omit hZF in
theorem vc_transitive_l {Z α V B F : M.Domain} (hZ : M.TransitiveSet Z) (hV : M.mem V Z)
    (hB : M.mem B Z) (cert : ∀ t, M.mem t Z → Vc_d α V B F t) :
    M.TransitiveSet V ∧ ∀ β, M.mem β α → ∀ W, Rd_entry_d β W F → M.TransitiveSet W := by
  have ho := (cert V hV).1
  have hf := (cert V hV).2.1
  have step β W (hβ : M.IsOrdinal β) (sub : M.MemberSubset β α) (hW : M.mem W Z)
      (eqn : ∀ t, M.mem t Z → Vc_step_d β B F W t) : M.TransitiveSet W := by
    intro x hx y hy
    have hyZ := hZ x (hZ W hW x hx) y hy
    obtain_dep ⟨γ, hγ, U, hU, hγU, xu⟩ := (eqn x (hZ W hW x hx)).mp hx
    obtain_dep ⟨δ, hδ, T, hT, hδT, yt⟩ :=
      ((cert y hyZ).2.2.1 γ (sub γ hγ) U hU hγU).mp (xu y hy)
    exact (eqn y hyZ).mpr ⟨δ, hβ.transitive γ hγ δ hδ, T, hT, hδT, yt⟩
  exact ⟨step α V ho (fun _ h => h) hV (fun t ht => (cert t ht).2.2.2),
    fun β hβ W hw => step β W (ho.mem hβ) (ho.transitive β hβ)
      (hZ B hB W (hf.bound_l hw).2) (fun t ht => (cert t ht).2.2.1 β hβ W (hf.bound_l hw).2 hw)⟩

omit hZF in
theorem Vr_d.transitive_l {Z α V : M.Domain} (hZ : M.TransitiveSet Z) (hV : M.mem V Z)
    (h : Vr_d Z α V) : M.TransitiveSet V := by
  obtain_dep ⟨_, _, hB, _, cert⟩ := h
  exact (vc_transitive_l hZ hV hB cert).1

/-- 相对 Vα 仍包含 α 的全部序数；这里只用给定历史，不要求载体满足 ZF。 -/
theorem Vr_d.ordinal_subset_l {Z α V : M.Domain} (hZ : M.TransitiveSet Z) (hV : M.mem V Z)
    (h : Vr_d Z α V) : M.MemberSubset α V := by
  obtain_dep ⟨B, F, _, hF, cert⟩ := h
  have ho := (cert V hV).1
  have hf := (cert V hV).2.1
  have domain β (hβ : M.mem β α) : M.mem β Z := by
    obtain_dep ⟨W, _, p, hp, hpf⟩ := hf.2.1 β hβ
    exact (hp.mem_l M hZ (hZ F hF p hpf)).1
  let ρ : Env M 2 := ⟨Fin.cases α (fun _ => F), fun _ => α⟩
  let φ : UnarySchema 2 := { code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (Formula.subset (.bound 1) .newest))) }
  have sat β : φ.denote ρ β ↔ M.mem β α → ∀ W, Rd_entry_d β W F → M.MemberSubset β W := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_subset_iff]; rfl
  have all β (hβ : M.mem β α) : ∀ W, Rd_entry_d β W F → M.MemberSubset β W := by
    apply (sat β).mp (ZF.mem_ind_l M hZF I φ ρ ?_ β) hβ
    intro β ih
    apply (sat β).mpr
    intro hβ W hβW γ hγ
    have hγα := ho.transitive β hβ γ hγ
    obtain_dep ⟨U, hU, hγU⟩ := hf.2.1 γ hγα
    exact ((cert γ (domain γ hγα)).2.2.1 β hβ W (hf.bound_l hβW).2 hβW).mpr
      ⟨γ, hγ, U, hU, hγU, (sat γ).mp (ih γ hγ) hγα U hγU⟩
  intro β hβ
  obtain_dep ⟨W, hW, hβW⟩ := hf.2.1 β hβ
  exact ((cert β (domain β hβ)).2.2.2).mpr ⟨β, hβ, W, hW, hβW, all β hβ W hβW⟩

/-- 传递载体计算的累积层包含于背景的同序数累积层。
    内部幂集可能只读到部分子集，向上的包含仍逐层成立。 -/
theorem Vr_d.subset_l {Z α U V : M.Domain} (tr : M.TransitiveSet Z) (uZ : M.mem U Z)
    (rel : Vr_d Z α U) (rank : V_d I α V) : M.MemberSubset U V := by
  obtain_dep ⟨B,F,bZ,_,cert⟩ := rel
  have fn := (cert U uZ).2.1
  have ord := v_ordinal_l I rank
  let ρ : Env M 2 := ⟨Fin.cases α (fun _ => F),fun _ => α⟩
  let φ : UnarySchema 2 := { code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE (.forallE
    (.imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 4)) (.imp
      (v_m kpair_convention_l (.bound 2) .newest) (Formula.subset (.bound 1) .newest))))) }
  have sat β : φ.denote ρ β ↔ M.mem β α → ∀ A W, Rd_entry_d β A F → V_d I β W → M.MemberSubset A W := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_forall_iff,
      rd_entry0_sat_l hZF.1,v_sat_l I hZF.1,Formula.satisfies_subset_iff]
    rfl
  have step {β A W} (br : V_d I β W) (aZ : M.mem A Z)
      (eqn : ∀ t, M.mem t Z → Vc_step_d β B F A t)
      (ih : ∀ γ, M.mem γ β → ∀ H L, Rd_entry_d γ H F → V_d I γ L → M.MemberSubset H L) :
      M.MemberSubset A W := by
    intro t ht
    obtain_dep ⟨γ,hγ,H,_,edge,inH⟩ := (eqn t (tr A aZ t ht)).mp ht
    obtain_dep ⟨L,low⟩ := ZF.v_exists_l I hZF ((v_ordinal_l I br).mem hγ)
    exact (ZF.v_unfold_l I hZF br t).mpr ⟨γ,L,hγ,low,fun a ha => ih γ hγ H L edge low a (inH a ha)⟩
  have all β : φ.denote ρ β := ZF.mem_ind_l M hZF I φ ρ (fun β ih => (sat β).mpr fun hβ A W edge low =>
    have aB := (fn.bound_l edge).2
    step low (tr B bZ A aB) (fun t ht => (cert t ht).2.2.1 β hβ A aB edge)
      (fun γ hγ => (sat γ).mp (ih γ hγ) (ord.transitive β hβ γ hγ))) β
  exact step rank uZ (fun t ht => (cert t ht).2.2.2) (fun γ hγ => (sat γ).mp (all γ) hγ)

/-- 两份递归的前段已经相同，则当前幂集并也相同；历史本身不必属于比较载体。 -/
theorem vc_step_eq_l {Z α β δ B C F G U U' : M.Domain} (hZ : M.TransitiveSet Z)
    (hf : Fn0_d α B F) (hg : Fn0_d β C G) (sub : M.MemberSubset δ α) (sm : M.MemberSubset δ β)
    (hU : M.mem U Z) (hU' : M.mem U' Z)
    (hu : ∀ t, M.mem t Z → Vc_step_d δ B F U t)
    (hv : ∀ t, M.mem t Z → Vc_step_d δ C G U' t)
    (prev : ∀ γ, M.mem γ δ → ∀ A A', Rd_entry_d γ A F → Rd_entry_d γ A' G → A = A') : U = U' := by
  apply hZF.1.eq_of_same_members U U'
  intro x
  constructor
  · intro hx
    obtain_dep ⟨γ, hγ, A, _, hγA, hxA⟩ := (hu x (hZ U hU x hx)).mp hx
    obtain_dep ⟨A', hA', hγA'⟩ := hg.2.1 γ (sm γ hγ)
    exact (hv x (hZ U hU x hx)).mpr ⟨γ, hγ, A', hA', hγA', prev γ hγ A A' hγA hγA' ▸ hxA⟩
  · intro hx
    obtain_dep ⟨γ, hγ, A', _, hγA', hxA'⟩ := (hv x (hZ U' hU' x hx)).mp hx
    obtain_dep ⟨A, hA, hγA⟩ := hf.2.1 γ (sub γ hγ)
    exact (hu x (hZ U' hU' x hx)).mpr ⟨γ, hγ, A, hA, hγA, (prev γ hγ A A' hγA hγA').symm ▸ hxA'⟩

/-- 只比较载体内的实际层值，因而也适用于两个模型共有的秩段。 -/
theorem vc_history_eq_l {Z α β B C F G : M.Domain} (hZ : M.TransitiveSet Z)
    (hf : Fn0_d α B F) (hg : Fn0_d β C G) (ho : M.IsOrdinal β) (sub : M.MemberSubset β α)
    (left : ∀ δ, M.mem δ β → ∀ U, Rd_entry_d δ U F →
      M.mem U Z ∧ ∀ t, M.mem t Z → Vc_step_d δ B F U t)
    (right : ∀ δ, M.mem δ β → ∀ U, Rd_entry_d δ U G →
      M.mem U Z ∧ ∀ t, M.mem t Z → Vc_step_d δ C G U t) :
    ∀ δ, M.mem δ β → ∀ U U', Rd_entry_d δ U F → Rd_entry_d δ U' G → U = U' := by
  let ρ : Env M 3 := ⟨Fin.cases β (Fin.cases F (fun _ => G)), fun _ => β⟩
  let φ : UnarySchema 3 := { code := closedₛ .imp (.mem .newest (.bound 1)) (.forallE (.forallE
    (.imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 4)) (.imp
      (rd_entry0_m (.bound 2) .newest (.bound 5)) (Formula.extensionalEq (.bound 1) .newest))))) }
  have sat δ : φ.denote ρ δ ↔ M.mem δ β → ∀ U U', Rd_entry_d δ U F → Rd_entry_d δ U' G → U = U' := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forall_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_extensionalEq_iff_eq hZF.1]; rfl
  intro δ hδ
  apply (sat δ).mp (ZF.mem_ind_l M hZF I φ ρ ?_ δ) hδ
  intro δ ih
  apply (sat δ).mpr
  intro hδ U U' hu hv
  exact vc_step_eq_l hZF hZ hf hg (fun γ hγ => sub γ (ho.transitive δ hδ γ hγ))
    (ho.transitive δ hδ) (left δ hδ U hu).1 (right δ hδ U' hv).1
    (left δ hδ U hu).2 (right δ hδ U' hv).2
    (fun γ hγ => (sat γ).mp (ih γ hγ) (ho.transitive δ hδ γ hγ))

theorem Vr_d.compare_l {Z α β V W : M.Domain} (hZ : M.TransitiveSet Z)
    (hV : M.mem V Z) (hW : M.mem W Z) (h : Vr_d Z α V) (k : Vr_d Z β W)
    (sub : M.MemberSubset β α) : M.MemberSubset W V ∧ (M.mem β α → M.mem W V) := by
  obtain_dep ⟨B, F, hB, _, hc⟩ := h
  obtain_dep ⟨C, G, hC, _, kc⟩ := k
  have hf := (hc V hV).2.1
  have hg := (kc W hW).2.1
  have all := vc_history_eq_l hZF hZ hf hg (kc W hW).1 sub
    (fun δ hδ U hu => ⟨hZ B hB U (hf.bound_l hu).2,
      fun t ht => (hc t ht).2.2.1 δ (sub δ hδ) U (hf.bound_l hu).2 hu⟩)
    (fun δ hδ U hu => ⟨hZ C hC U (hg.bound_l hu).2,
      fun t ht => (kc t ht).2.2.1 δ hδ U (hg.bound_l hu).2 hu⟩)
  have member x (hx : M.mem x W) : M.mem x V := by
    have hxZ := hZ W hW x hx
    obtain_dep ⟨δ, hδ, Q, _, hδQ, hxQ⟩ := ((kc x hxZ).2.2.2).mp hx
    obtain_dep ⟨P, hP, hδP⟩ := hf.2.1 δ (sub δ hδ)
    exact ((hc x hxZ).2.2.2).mpr ⟨δ, sub δ hδ, P, hP, hδP, (all δ hδ P Q hδP hδQ).symm ▸ hxQ⟩
  refine ⟨member, fun hβ => ?_⟩
  obtain_dep ⟨P, hP, hβP⟩ := hf.2.1 β hβ
  have eq := vc_step_eq_l hZF hZ hf hg sub (fun _ h => h) (hZ B hB P hP) hW
    (fun x hx => (hc x hx).2.2.1 β hβ P hP hβP) (fun x hx => (kc x hx).2.2.2) all
  exact ((hc W hW).2.2.2).mpr ⟨β, hβ, P, hP, hβP, fun x hx => eq.symm ▸ hx⟩

theorem Vr_d.unique_l {Z α V W : M.Domain} (hZ : M.TransitiveSet Z)
    (hV : M.mem V Z) (hW : M.mem W Z) (h : Vr_d Z α V) (k : Vr_d Z α W) : V = W :=
  hZF.1.eq_of_same_members V W (fun x => ⟨(k.compare_l hZF hZ hW hV h (fun _ h => h)).1 x,
    (h.compare_l hZF hZ hV hW k (fun _ h => h)).1 x⟩)

/-- 极限相对秩层包含源中已有的配对；只提高有限个层号。 -/
theorem Vr_d.pair_mem_l {Z α V x y p : M.Domain} (hZ : M.TransitiveSet Z)
    (hV : M.mem V Z) (hv : Vr_d Z α V) (hα : M.IsLimitOrdinal α)
    (hx : M.mem x V) (hy : M.mem y V) (hpZ : M.mem p Z) (hp : Pair_d M p x y) : M.mem p V := by
  obtain_dep ⟨B, F, _, _, cert⟩ := hv
  have fn := (cert V hV).2.1
  have hxZ := hZ V hV x hx
  have hyZ := hZ V hV y hy
  obtain_dep ⟨β, hβ, P, hP, hβP, hxP⟩ := ((cert x hxZ).2.2.2).mp hx
  obtain_dep ⟨γ, hγ, Q, hQ, hγQ, hyQ⟩ := ((cert y hyZ).2.2.2).mp hy
  have joint : ∃ δ, M.mem δ α ∧ M.mem β δ ∧ M.mem γ δ := by
    rcases hα.1.wellOrder.linear.compare β hβ γ hγ with eq | lt | gt
    · obtain_dep ⟨δ, hδ, hγδ⟩ := hα.2.2 γ hγ
      exact ⟨δ, hδ, hZF.1.eq_of_same_members β γ eq ▸ hγδ, hγδ⟩
    · obtain_dep ⟨δ, hδ, hγδ⟩ := hα.2.2 γ hγ
      exact ⟨δ, hδ, (hα.1.mem hδ).transitive γ hγδ β lt, hγδ⟩
    · obtain_dep ⟨δ, hδ, hβδ⟩ := hα.2.2 β hβ
      exact ⟨δ, hδ, hβδ, (hα.1.mem hδ).transitive β hβδ γ gt⟩
  obtain_dep ⟨δ, hδ, hβδ, hγδ⟩ := joint
  obtain_dep ⟨U, hU, hδU⟩ := fn.2.1 δ hδ
  have hxU := ((cert x hxZ).2.2.1 δ hδ U hU hδU).mpr ⟨β, hβδ, P, hP, hβP, hxP⟩
  have hyU := ((cert y hyZ).2.2.1 δ hδ U hU hδU).mpr ⟨γ, hγδ, Q, hQ, hγQ, hyQ⟩
  exact ((cert p hpZ).2.2.2).mpr ⟨δ, hδ, U, hU, hδU,
    fun t ht => ((hp t).mp ht).elim (fun eq => eq ▸ hxU) (fun eq => eq ▸ hyU)⟩

theorem Vr_d.kpair_mem_l {Z α V x y p : M.Domain} (hZ : M.TransitiveSet Z)
    (hV : M.mem V Z) (hv : Vr_d Z α V) (hα : M.IsLimitOrdinal α)
    (hx : M.mem x V) (hy : M.mem y V) (hpZ : M.mem p Z) (hp : KPair_d M p x y) : M.mem p V := by
  obtain_dep ⟨s, t, hs, ht, hp⟩ := hp
  have hsZ := hZ p hpZ s ((hp s).mpr (Or.inl rfl))
  have htZ := hZ p hpZ t ((hp t).mpr (Or.inr rfl))
  have hsV := hv.pair_mem_l hZF hZ hV hα hx hx hsZ
    (fun z => (hs z).trans ⟨Or.inl, fun h => h.elim id id⟩)
  exact hv.pair_mem_l hZF hZ hV hα hsV (hv.pair_mem_l hZF hZ hV hα hx hy htZ ht) hpZ hp

end YesMetaZFC.SetTheory
