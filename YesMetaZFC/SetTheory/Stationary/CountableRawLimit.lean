import YesMetaZFC.SetTheory.Stationary.CountableTransition
import YesMetaZFC.SetTheory.Stationary.CountableCarrierFamily

/-! # 同一 SH14 塔列的未截断原始直极限 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- 只保留实际塔高、原条件和支撑；阶段泛型由 SH14 构造。 -/
structure Cr_context_d (ω m W P R a U K η L ρ : M.Domain) (G : M.Domain → Prop) : Prop where
  omega : M.IsOmega ω
  rank : V_d I m W
  carrier : Ft_carrier_d I ω W P
  order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d (M := M) b c
  generic : Generic_d M P R P G
  condition : G a
  union : M.IsUnionOf U a
  capture : ∀ X, M.mem X a → Sh14_d I ω η U X
  power : M.IsPowerSetOf U K
  heights : M.IsSetFunctionFromTo I η ω L
  woodin : ∀ i δ, Rd_entry_d i δ η → Woodin_d I δ
  boundRank : V_d I ρ K
  bound : ∀ i δ, Rd_entry_d i δ η → M.mem δ ρ
  below : M.mem ρ m

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure Cr_stage_m (hZF : M.Models ZF) (ω η : M.Domain) where
  index : M.Domain
  height : M.Domain
  set : M.Domain
  conditions : M.Domain
  relation : M.Domain
  edge : Rd_entry_d index height η
  rank : V_d (kp_pair_l (ZF.modelsKP hZF)) height set
  carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω set conditions
  order : ∀ b c, Entry_d M b c relation ↔ M.mem b conditions ∧ M.mem c conditions ∧ Ft_le_d (M := M) b c

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)

include h in
theorem Cr_context_d.stage_l (i : M.Domain) (hi : M.mem i ω) :
    ∃ s : Cr_stage_m Z ω η, s.index = i := by
  obtain_dep ⟨δ,_,edge⟩ := h.heights.2.2 i hi
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z ((v_ordinal_l I h.boundRank).mem (h.bound i δ edge))
  obtain_dep ⟨Q,carrier⟩ := ct_carrier_exists_l I Z ω V
  obtain_dep ⟨S,order,_⟩ := ct_order_exists_l Z carrier
  exact ⟨⟨i,δ,V,Q,S,edge,rank,carrier,order⟩,rfl⟩

include h in
theorem Cr_context_d.low_generic_l (s : Cr_stage_m Z ω η) :
    Generic_d M s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p) := by
  have δρ := h.bound _ _ s.edge
  have δm := (v_ordinal_l I h.rank).transitive ρ h.below s.height δρ
  obtain_dep ⟨_,_,_,_,regular,_,_,_⟩ := h.woodin _ _ s.edge
  exact sh14_restriction_generic_l hZFC h.omega h.rank h.carrier h.order h.generic h.condition
    h.union h.capture h.power s.edge regular.isLimitOrdinal s.rank
    (ZF.v_mono_l I Z s.rank h.boundRank ((v_ordinal_l I h.boundRank).transitive s.height δρ))
    (ZF.v_mono_l I Z s.rank h.rank ((v_ordinal_l I h.rank).transitive s.height δm))
    s.carrier s.order

theorem Cr_stage_m.compare_l (hZF : M.Models ZF) (s t : Cr_stage_m hZF ω η) :
    M.MemberSubset s.conditions t.conditions ∨ M.MemberSubset t.conditions s.conditions := by
  let J := kp_pair_l (ZF.modelsKP hZF)
  have δ := v_ordinal_l J s.rank
  have ε := v_ordinal_l J t.rank
  have hKP := ZF.modelsKP hZF
  rcases δ.trichotomy hZF.1 ε (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP s.height t.height) with eq | lt | gt
  · exact Or.inl (Ct_carrier_d.mono_l J s.carrier t.carrier
      (ZF.v_mono_l J hZF s.rank t.rank fun x hx => (eq x).mp hx))
  · exact Or.inl (Ct_carrier_d.mono_l J s.carrier t.carrier (ZF.v_mono_l J hZF s.rank t.rank (ε.transitive s.height lt)))
  · exact Or.inr (Ct_carrier_d.mono_l J t.carrier s.carrier (ZF.v_mono_l J hZF t.rank s.rank (δ.transitive t.height gt)))

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {P R : M.Domain} {G : M.Domain → Prop}
  (upperOrder : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (upperGeneric : Generic_d M P R P G) (ω η : M.Domain)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 资格只要求原条件属于某个低阶段；值域没有秩截断。 -/
noncomputable def Cr_rep_m (G : M.Domain → Prop) :=
  {r : Ft_rep_m I G // ∃ i δ V, Rd_entry_d i δ η ∧ V_d I δ V ∧ Ct_cond_d I ω V r.condition}

noncomputable def cr_setoid_l : Setoid (Cr_rep_m hZF ω η G) where
  r := fun r s => Ft_eq_d I r.val s.val
  iseqv := ⟨fun r => ft_eq_refl_l hZF r.val,fun e => e.symm_l hZF,
    fun e f => e.trans_l hZF upperOrder upperGeneric f⟩

noncomputable abbrev Cr_raw_m := Quotient (cr_setoid_l hZF upperOrder upperGeneric ω η)

noncomputable def cr_to_high_l : Cr_raw_m hZF upperOrder upperGeneric ω η → Ft_raw_m hZF upperOrder upperGeneric :=
  Quotient.lift (fun r => ft_class_l hZF upperOrder upperGeneric r.val)
    (fun r s eq => (ft_class_eq_l hZF upperOrder upperGeneric r.val s.val).mpr eq)

noncomputable def cr_member_d (q p : Cr_raw_m hZF upperOrder upperGeneric ω η) : Prop :=
  Quotient.liftOn₂ q p (fun r s => Ft_mem_d I r.val s.val)
    (fun _ _ _ _ e f => propext (ft_atom_congr_l hZF upperOrder upperGeneric e f))

theorem cr_to_high_injective_l : Function.Injective (cr_to_high_l hZF upperOrder upperGeneric ω η) := by
  intro q p
  induction q using Quotient.inductionOn with
  | h r =>
    induction p using Quotient.inductionOn with
    | h s =>
      exact fun eq => Quotient.sound ((ft_class_eq_l hZF upperOrder upperGeneric r.val s.val).mp eq)

theorem cr_to_high_member_l (q p : Cr_raw_m hZF upperOrder upperGeneric ω η) :
    ft_member_d hZF upperOrder upperGeneric (cr_to_high_l hZF upperOrder upperGeneric ω η q) (cr_to_high_l hZF upperOrder upperGeneric ω η p) ↔
      cr_member_d hZF upperOrder upperGeneric ω η q p := by
  induction q using Quotient.inductionOn with
  | h r =>
    induction p using Quotient.inductionOn with
    | h s => exact Iff.rfl

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)

local_alias "S₀" => Cr_stage_m Z ω η
local_alias "C₀" => Cr_raw_m Z h.order h.generic ω η

/-- 阶段图原样进入极限，只附上该阶段的资格证书。 -/
noncomputable def cr_stage_map_l (s : S₀) : Ft_raw_m Z s.order (h.low_generic_l hZFC s) → C₀ :=
  Quotient.lift (fun r => Quotient.mk (cr_setoid_l Z h.order h.generic ω η)
    ⟨ct_factor_rep_l Z r,s.index,s.height,s.set,s.edge,s.rank,(s.carrier _).mp r.generic.1⟩) (by
      intro r t eq
      obtain_dep ⟨b,hb,hr,ht,comp⟩ := (show Ft_eq_d I r t from eq)
      exact Quotient.sound (show Ft_eq_d I (ct_factor_rep_l Z r) (ct_factor_rep_l Z t) from
        ⟨b,hb.2,hr,ht,comp⟩))

theorem cr_stage_high_l (s : S₀) (q : Ft_raw_m Z s.order (h.low_generic_l hZFC s)) :
    cr_to_high_l Z h.order h.generic ω η (cr_stage_map_l hZFC h s q) =
      ct_factor_l Z s.order (h.low_generic_l hZFC s) h.order h.generic q := by
  induction q using Quotient.inductionOn with
  | h r => rfl

theorem cr_stage_transition_l (s t : S₀) (sub : M.MemberSubset s.conditions t.conditions)
    (q : Ft_raw_m Z s.order (h.low_generic_l hZFC s)) :
    cr_stage_map_l hZFC h t
      (ct_transition_l Z s.order (h.low_generic_l hZFC s) t.order (h.low_generic_l hZFC t) sub q) =
      cr_stage_map_l hZFC h s q := by
  apply cr_to_high_injective_l Z h.order h.generic ω η
  rw [cr_stage_high_l,cr_stage_high_l]
  exact ct_transition_comm_l Z s.order (h.low_generic_l hZFC s) t.order
    (h.low_generic_l hZFC t) h.order h.generic sub q

theorem cr_stage_eq_l (s : S₀) (q p : Ft_raw_m Z s.order (h.low_generic_l hZFC s)) :
    cr_stage_map_l hZFC h s q = cr_stage_map_l hZFC h s p ↔ q = p := by
  refine ⟨fun eq => ?_,congrArg (cr_stage_map_l hZFC h s)⟩
  have eq' := congrArg (cr_to_high_l Z h.order h.generic ω η) eq
  rw [cr_stage_high_l,cr_stage_high_l] at eq'
  exact ct_factor_injective_l Z s.order (h.low_generic_l hZFC s) h.order h.generic
    h.omega s.rank s.carrier h.carrier eq'

theorem cr_stage_mem_l (s : S₀) (q p : Ft_raw_m Z s.order (h.low_generic_l hZFC s)) :
    cr_member_d Z h.order h.generic ω η (cr_stage_map_l hZFC h s q) (cr_stage_map_l hZFC h s p) ↔
      ft_member_d Z s.order (h.low_generic_l hZFC s) q p := by
  rw [← cr_to_high_member_l,cr_stage_high_l,cr_stage_high_l]
  exact ct_factor_member_l Z s.order (h.low_generic_l hZFC s) h.order h.generic
    h.omega s.rank s.carrier h.carrier q p

theorem cr_stage_cover_l (q : C₀) :
    ∃ s : S₀, ∃ p : Ft_raw_m Z s.order (h.low_generic_l hZFC s), cr_stage_map_l hZFC h s p = q := by
  induction q using Quotient.inductionOn with
  | h r =>
    obtain_dep ⟨i,δ,V,edge,rank,cond⟩ := r.property
    obtain_dep ⟨Q,carrier⟩ := ct_carrier_exists_l I Z ω V
    obtain_dep ⟨S,order,_⟩ := ct_order_exists_l Z carrier
    let s : S₀ := ⟨i,δ,V,Q,S,edge,rank,carrier,order⟩
    let p : Ft_rep_m I (fun b => M.mem b Q ∧ G b) := ⟨r.val.condition,r.val.support,
      r.val.union,r.val.graph,r.val.function,r.val.domain,⟨(carrier _).mpr cond,r.val.generic⟩⟩
    refine ⟨s,ft_class_l Z s.order (h.low_generic_l hZFC s) p,?_⟩
    rcases r with ⟨r,hr⟩
    cases r
    rfl

theorem cr_stage_common_l (hZF : M.Models ZF) (s t : Cr_stage_m hZF ω η) :
    ∃ k : Cr_stage_m hZF ω η,
    M.MemberSubset s.conditions k.conditions ∧ M.MemberSubset t.conditions k.conditions := by
  rcases s.compare_l hZF t with sub | sub
  · exact ⟨t,sub,fun _ hx => hx⟩
  · exact ⟨s,fun _ hx => hx,sub⟩

/-- 有限多个极限元素在同一个真实低塔阶段已有代表。 -/
theorem cr_stage_params_l {n : Nat} (q : Fin n → C₀) :
    ∃ s : S₀, ∃ p : Fin n → Ft_raw_m Z s.order (h.low_generic_l hZFC s),
      ∀ i, cr_stage_map_l hZFC h s (p i) = q i := by
  induction n with
  | zero =>
    obtain_dep ⟨i,_,hi⟩ := h.omega.1.1
    obtain_dep ⟨s,_⟩ := h.stage_l hZFC i hi
    exact ⟨s,Fin.elim0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨s,x,ex⟩ := cr_stage_cover_l hZFC h (q 0)
    obtain_dep ⟨t,y,ey⟩ := ih (fun i => q i.succ)
    obtain_dep ⟨k,sk,tk⟩ := cr_stage_common_l Z s t
    let up₁ := ct_transition_l Z s.order (h.low_generic_l hZFC s) k.order (h.low_generic_l hZFC k) sk
    let up₂ := ct_transition_l Z t.order (h.low_generic_l hZFC t) k.order (h.low_generic_l hZFC k) tk
    refine ⟨k,Fin.cases (up₁ x) (fun i => up₂ (y i)),?_⟩
    exact Fin.cases ((cr_stage_transition_l hZFC h s k sk x).trans ex)
      (fun i => (cr_stage_transition_l hZFC h t k tk (y i)).trans (ey i))

/-- 相等及成员在共同低阶段已有同一判别。 -/
theorem cr_pair_stage_l (q p : C₀) :
    ∃ s : S₀, ∃ x y : Ft_raw_m Z s.order (h.low_generic_l hZFC s),
      cr_stage_map_l hZFC h s x = q ∧ cr_stage_map_l hZFC h s y = p ∧
      (q = p ↔ x = y) ∧
      (cr_member_d Z h.order h.generic ω η q p ↔ ft_member_d Z s.order (h.low_generic_l hZFC s) x y) := by
  obtain_dep ⟨s,w,ew⟩ := cr_stage_params_l hZFC h (fun i : Fin 2 => [q,p].get i)
  have e₀ : cr_stage_map_l hZFC h s (w 0) = q := ew 0
  have e₁ : cr_stage_map_l hZFC h s (w 1) = p := ew 1
  refine_pack ⟨s,w 0,w 1,e₀,e₁,?_,?_⟩
  · rw [← e₀,← e₁]
    exact cr_stage_eq_l hZFC h s (w 0) (w 1)
  · rw [← e₀,← e₁]
    exact cr_stage_mem_l hZFC h s (w 0) (w 1)

/-- 相容锥在每个极限点有唯一值；无需选择宿主代表或阶段。 -/
theorem cr_cocone_l {T : Type v}
    (f : ∀ s : S₀, Ft_raw_m Z s.order (h.low_generic_l hZFC s) → T)
    (comm : ∀ (s t : S₀) (sub : M.MemberSubset s.conditions t.conditions) x,
      f t (ct_transition_l Z s.order (h.low_generic_l hZFC s) t.order (h.low_generic_l hZFC t) sub x) = f s x)
    (q : C₀) :
    let P (y : T) := ∃ s : S₀, ∃ x : Ft_raw_m Z s.order (h.low_generic_l hZFC s),
      cr_stage_map_l hZFC h s x = q ∧ f s x = y
    ∃ y, P y ∧ ∀ y', P y' → y' = y := by
  obtain_dep ⟨s,x,hx⟩ := cr_stage_cover_l hZFC h q
  refine ⟨f s x,⟨s,x,hx,rfl⟩,?_⟩
  rintro y ⟨t,w,hw,ey⟩
  obtain_dep ⟨k,sk,tk⟩ := cr_stage_common_l Z s t
  let up₁ := ct_transition_l Z s.order (h.low_generic_l hZFC s) k.order (h.low_generic_l hZFC k) sk
  let up₂ := ct_transition_l Z t.order (h.low_generic_l hZFC t) k.order (h.low_generic_l hZFC k) tk
  have eq : up₂ w = up₁ x := (cr_stage_eq_l hZFC h k (up₂ w) (up₁ x)).mp
    (((cr_stage_transition_l hZFC h t k tk w).trans hw).trans
      (((cr_stage_transition_l hZFC h s k sk x).trans hx).symm))
  exact ey.symm.trans ((comm t k tk w).symm.trans ((congrArg (f k) eq).trans (comm s k sk x)))

noncomputable def cr_structure_l : Structure.{u} where
  Domain := C₀
  nonempty := by
    obtain_dep ⟨i,_,hi⟩ := h.omega.1.1
    obtain_dep ⟨s,_⟩ := h.stage_l hZFC i hi
    obtain ⟨p⟩ := (ft_structure_l Z s.order (h.low_generic_l hZFC s)).nonempty
    exact ⟨cr_stage_map_l hZFC h s p⟩
  mem := cr_member_d Z h.order h.generic ω η

local_alias "N₀" => cr_structure_l hZFC h
local_alias "N₁" => ft_structure_l (ZFC.models_zf_l hZFC) h.order h.generic
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 有限参数先集中到一个低阶段，上商的见证在那里已有实际函数图。 -/
theorem cr_witness_l {n : Nat} (φ : Formula 0 (n+1)) (closed : φ.FreeClosed)
    (ξ : Env (N₀) n) (ν : Env (N₁) n) (map : ∀ i, ν.bound i = (k) (ξ.bound i))
    (truth : ∃ x, Definitional.Semantics.satisfies Semantics.interpretation (ν.push x) φ) :
    ∃ y, Definitional.Semantics.satisfies Semantics.interpretation (ν.push ((k) y)) φ := by
  obtain_dep ⟨s,q,eq⟩ := cr_stage_params_l hZFC h ξ.bound
  let gen := h.low_generic_l hZFC s
  obtain ⟨o⟩ := (ft_structure_l Z s.order gen).nonempty
  let τ : Env (ft_structure_l Z s.order gen) n := ⟨q,fun _ => o⟩
  have read i : ν.bound i = ct_factor_l Z s.order gen h.order h.generic (τ.bound i) :=
    (map i).trans (((congrArg (k) (eq i)).symm).trans (cr_stage_high_l hZFC h s (q i)))
  obtain_dep ⟨y,hy⟩ := ct_factor_witness_l hZFC h.omega s.rank h.rank s.carrier h.carrier
    s.order gen h.order h.generic φ closed τ ν read truth
  exact ⟨cr_stage_map_l hZFC h s y,(cr_stage_high_l hZFC h s y).symm ▸ hy⟩

theorem cr_elementary_l {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed)
    (ξ : Env (N₀) n) (ν : Env (N₁) n) (map : ∀ i, ν.bound i = (k) (ξ.bound i)) :
    Definitional.Semantics.satisfies Semantics.interpretation ν φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation ξ φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at closed
  case truth => exact Iff.rfl
  case falsum => exact Iff.rfl
  case mem x y =>
    cases x with
    | free i => cases closed.1
    | bound i =>
      cases y with
      | free j => cases closed.2
      | bound j =>
        change ft_member_d Z h.order h.generic (ν.bound i) (ν.bound j) ↔
          cr_member_d Z h.order h.generic ω η (ξ.bound i) (ξ.bound j)
        rw [map i,map j]
        exact cr_to_high_member_l Z h.order h.generic ω η _ _
  case atom s hs ts => exact (Nat.not_lt_zero _ hs).elim
  case neg φ ih => exact not_congr (ih closed ξ ν map)
  case conj φ ψ ih jh => exact and_congr (ih closed.1 ξ ν map) (jh closed.2 ξ ν map)
  case disj φ ψ ih jh => exact or_congr (ih closed.1 ξ ν map) (jh closed.2 ξ ν map)
  case imp φ ψ ih jh => exact imp_congr (ih closed.1 ξ ν map) (jh closed.2 ξ ν map)
  case iff φ ψ ih jh => exact iff_congr (ih closed.1 ξ ν map) (jh closed.2 ξ ν map)
  case existsE φ ih =>
    change (∃ x, Definitional.Semantics.satisfies Semantics.interpretation (ν.push x) φ) ↔
      (∃ y, Definitional.Semantics.satisfies Semantics.interpretation (ξ.push y) φ)
    constructor
    · intro truth
      obtain_dep ⟨y,hy⟩ := cr_witness_l hZFC h φ closed ξ ν map truth
      exact ⟨y,(ih closed (ξ.push y) (ν.push ((k) y)) (Fin.cases rfl map)).mp hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨(k) y,(ih closed (ξ.push y) (ν.push ((k) y)) (Fin.cases rfl map)).mpr hy⟩
  case forallE φ ih =>
    change (∀ x, Definitional.Semantics.satisfies Semantics.interpretation (ν.push x) φ) ↔
      (∀ y, Definitional.Semantics.satisfies Semantics.interpretation (ξ.push y) φ)
    constructor
    · exact fun truth y => (ih closed (ξ.push y) (ν.push ((k) y)) (Fin.cases rfl map)).mp (truth _)
    · intro truth
      apply Classical.byContradiction
      intro no
      have ex : ∃ x, ¬ Definitional.Semantics.satisfies Semantics.interpretation (ν.push x) φ := by
        apply Classical.byContradiction
        intro none
        exact no (fun x => Classical.byContradiction (fun nx => none ⟨x,nx⟩))
      obtain_dep ⟨y,hy⟩ := cr_witness_l hZFC h (.neg φ) closed ξ ν map ex
      exact hy ((ih closed (ξ.push y) (ν.push ((k) y)) (Fin.cases rfl map)).mpr (truth y))

theorem cr_project_elementary_l {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ξ : Env (N₀) n) (ν : Env (N₁) n) (map : ∀ i, ν.bound i = (k) (ξ.bound i)) :
    Formula.satisfies ν φ ↔ Formula.satisfies ξ φ :=
  (source_core_sat_l φ ν).symm.trans
    ((cr_elementary_l hZFC h (source_core_l φ) (source_core_closed_l φ closed) ξ ν map).trans
      (source_core_sat_l φ ξ))

/-- 同前驱公式传到上商，再由实际因子的单射性读回等号。 -/
theorem cr_extensional_l : Extensional (N₀) := by
  refine ⟨fun q p same => ?_⟩
  let ξ : Env (N₀) 2 := ⟨fun i => [q,p].get i,fun _ => q⟩
  let ν : Env (N₁) 2 := ⟨fun i => (k) (ξ.bound i),fun _ => (k) q⟩
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := by simp [φ,Formula.extensionalEq,Definitional.Formula.FreeClosed]
  have lowTruth : Formula.satisfies ξ φ := (Formula.satisfies_extensionalEq_iff ξ ..).mpr same
  have highTruth := (cr_project_elementary_l hZFC h φ closed ξ ν (fun _ => rfl)).mpr lowTruth
  have ext := ft_extensional_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic
  exact cr_to_high_injective_l Z h.order h.generic ω η
    ((Formula.satisfies_extensionalEq_iff_eq ext ν ..).mp highTruth)

/-- 未截断原始极限实际满足 ZFC，逐条公理经同一初等因子读回。 -/
theorem cr_models_zfc_l : (N₀).Models ZFC := by
  refine ⟨cr_extensional_l hZFC h,fun sentence hs free => ?_⟩
  let ξ : Env (N₀) 0 := ⟨Fin.elim0,free⟩
  let ν : Env (N₁) 0 := ⟨Fin.elim0,fun i => (k) (free i)⟩
  have model := ft_models_zfc_l hZFC h.omega h.rank (Ft_carrier_d.refines_l _ h.carrier) h.order h.generic
  exact (cr_project_elementary_l hZFC h sentence.formula sentence.freeClosed ξ ν
    (fun i => Fin.elim0 i)).mp (model.2 sentence hs ν.free)

end YesMetaZFC.SetTheory.Stationary
