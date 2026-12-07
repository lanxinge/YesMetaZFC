import YesMetaZFC.SetTheory.Pmax.Condition.ConditionSet
import YesMetaZFC.SetTheory.Pmax.Closure.DescendingLowerBoundLR
import YesMetaZFC.Model.Forcing.Closed.Basic
import YesMetaZFC.Model.Forcing.Distributive.NoNewReals

/-! # 实际集合 Pmax 的内部闭性与无新实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 集合载体和关系分别精确读取原条件和原历史见证。 -/
structure Co_pmax_poset_d (Z₀ : M.Models ZF) (ω Ω z B R : M.Domain) : Prop where
  carrier : ∀ p, M.mem p B ↔ Nonempty (Co_pmax_condition_d Z₀ ω Ω z p)
  relation : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z₀)) R B
  edges : ∀ p q (P : Co_pmax_condition_d Z₀ ω Ω z p) (Q : Co_pmax_condition_d Z₀ ω Ω z q),
    Entry_d M q p R ↔ p = q ∨ Co_pmax_lt_d Z₀ P Q
  order : Cond_order_d M B R B

/-- 由同一实际 HC 层构造力迫载体及原加强的反身闭包。 -/
theorem co_pmax_poset_l {ω Ω z : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) :
    ∃ B R, Co_pmax_poset_d Z ω Ω z B R := by
  obtain_dep ⟨B,R,carrier,rel,edges⟩ := co_pmax_relation_l Z wf hw hΩ (z := z)
  refine_pack ⟨B,R,carrier,rel,edges,⟨?_,?_,?_⟩⟩
  · intro p pB
    obtain ⟨P⟩ := (carrier p).mp pB
    exact (edges p p P P).mpr (.inl rfl)
  · intro p q r pB qB rB pq qr
    obtain ⟨P⟩ := (carrier p).mp pB
    obtain ⟨Q⟩ := (carrier q).mp qB
    obtain ⟨T⟩ := (carrier r).mp rB
    rcases (edges q p Q P).mp pq with eq | pq
    · exact eq ▸ qr
    rcases (edges r q T Q).mp qr with eq | qr
    · exact eq ▸ (edges q p Q P).mpr (.inr pq)
    exact (edges r p T P).mpr (.inr (co_pmax_lt_trans_l CM wf hw zero T Q P qr pq))
  · intro p _ pz
    exact (KP.mem_irrefl_d K B (rel.2 p B pz).2).elim

/-- 对同一个实际集合偏序，原下降链定理兑现力迫框架的内部可数闭性。 -/
theorem Co_pmax_poset_d.closed_lr_l {ω Ω Λ m B₀ K₀ z B R : M.Domain}
    (P : Co_pmax_poset_d Z ω Ω z B R) (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    Closed_d I B R B ω := by
  intro E chain
  have roots i p (ip : Rd_entry_d i p E) := (P.carrier p).mp (chain.1.output_mem_of_pairMember ip)
  have lower := chain_lower_l P.order Z hw chain
  obtain_dep ⟨q,Q,hq⟩ := cl_nonincreasing_lower_bound_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
    chain.1.1 chain.1.2.1 roots (fun ij ip jq A C => (P.edges _ _ A C).mp (lower _ _ _ _ ij ip jq))
  have qb := (P.carrier q).mpr ⟨Q⟩
  refine ⟨q,qb,fun e => KP.mem_irrefl_d K B (e ▸ qb),fun i p ip => ?_⟩
  obtain ⟨A⟩ := roots i p ip
  exact (P.edges p q A Q).mpr (hq i p ip A)

/-- 同一实际偏序同时交任意实际可数列的开稠密要求。 -/
theorem Co_pmax_poset_d.distributive_lr_l {ω Ω Λ m B₀ K₀ z B R : M.Domain}
    (P : Co_pmax_poset_d Z ω Ω z B R) (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    Distributive_d (M := M) B R B ω :=
  closed_distributive_l P.order Z (ZFC.dc_l I CM hw) hw (P.closed_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc)

/-- 同一实际偏序的普通泛型扩张中，每个自然数子集都由一个旧实数的规范名称取值。 -/
theorem Co_pmax_poset_d.no_new_reals_lr_l {ω Ω Λ m B₀ K₀ z B R : M.Domain}
    (P : Co_pmax_poset_d Z ω Ω z B R) (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    {U : M.Domain → Prop} (generic : Generic_d M B R B U)
    {b w t : M.Domain} {W x : Name_quot_l M B R B U} (hb : U b)
    (hw₀ : Check_d M b ω w) (hv : Qval_d M B R B U w W) (ht : Qval_d M B R B U t x)
    (hx : ∀ y, y ∈ x → y ∈ W) : ∃ a s, M.MemberSubset a ω ∧ Check_d M b a s ∧ Qval_d M B R B U s x :=
  no_new_reals_l P.order Z generic (P.distributive_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc) hb hw₀ hv ht hx

end YesMetaZFC.SetTheory.Pmax
