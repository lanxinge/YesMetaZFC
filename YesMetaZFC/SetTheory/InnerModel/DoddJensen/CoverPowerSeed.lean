import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerFactor

/-! # 因子固定临界点，恒等代表正是该序数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ B j E F G q Y i p V : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ) (move : Rd_entry_d κ δ j) (kd : M.mem κ δ)
  (r : Dj_rows_d k ω κ E V Y i G q) (gb : M.MemberSubset G B)
  (s : Dj_seed_factor_d κ j q Y F p)
include Z s

namespace Dj_seed_factor_d

/-- 若传递集的成员全在因子的值域内，它们的原像都只能是自身。 -/
theoremₛ fixed_l (ty : M.TransitiveSet Y) {a} (ta : M.TransitiveSet a)
    (all : ∀ x, M.mem x a → ∃ v, Rd_entry_d v x p) {v} (va : Rd_entry_d v a p) :
    v = a ∧ ∀ x, M.mem x a → Rd_entry_d x x p := by
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => p), fun _ => a⟩
  let φ : UnarySchema 2 := ⟨closedₛ .imp (.mem .newest (.bound 1))
    (rd_entry0_m .newest .newest (.bound 2))⟩
  have read x : φ.denote ρ x ↔ M.mem x a → Rd_entry_d x x p := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have fix {x z} (zx : Rd_entry_d z x p) (ih : ∀ b, M.mem b x → Rd_entry_d b b p) : z = x := by
    apply Z.1.eq_of_same_members
    intro b
    constructor
    · intro bz
      obtain_dep ⟨c, _, bc⟩ := s.function.2.1 b (ty z (s.function.bound_l zx).1 b bz)
      have cx := (s.member bc zx).mp bz
      exact (s.inject bc (ih c cx)).symm ▸ cx
    · exact fun bx => (s.member (ih b bx) zx).mpr bx
  have low x (xa : M.mem x a) : Rd_entry_d x x p := by
    apply (read x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x) xa
    intro y ih
    apply (read y).mpr
    intro ya
    obtain_dep ⟨z, zy⟩ := all y ya
    have eq := fix zy (fun b by' => (read b).mp (ih b by') (ta y ya b by'))
    exact eq ▸ zy
  exact ⟨fix va low, low⟩

include hw h move kd r gb

theoremₛ constant_l {a b x} (ax : Rd_entry_d a x i) (ab : Rd_entry_d a b j) :
    Rd_entry_d x b p := by
  obtain_dep ⟨_, f, con, fx⟩ := (r.constant a x).mp ax
  obtain_dep ⟨A, fa⟩ := h.value_l (gb f (r.values.bound_l fx).1)
  let φ : Formula 1 3 := rs_const_m .newest (.bound 1) (.bound 2)
  let ρ (d z u : M.Domain) : Env M 3 := ⟨Fin.cases d (Fin.cases z (fun _ => u)), fun _ => d⟩
  have read d z u : Formula.satisfies (ρ d z u) φ ↔ Rs_const_d d z u := rs_const_sat_l Z.1 ..
  have tr := h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (.forallMem _ (rd_entry0_delta_l ..))
    (ρ κ a f) (ρ δ b A) (Fin.cases move (Fin.cases ab (fun _ => fa)))
  exact (s.value x b).mpr ⟨f, A, fx, fa, (read δ b A).mp (tr.mp ((read κ a f).mpr con)) κ kd⟩

theoremₛ seed_l (ok : M.IsOrdinal κ) (ke : M.MemberSubset κ E) :
    ∃ v, Rd_entry_d v κ p := by
  let D := dj_core_model_l Z ω
  let a : D.Domain := ⟨κ,dj_core_ordinal_l Z κ ok⟩
  let l := ZF.modelsKP (dj_core_zf_l Z hw)
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨t,ft,id⟩ := fn0_identity_l l a
  let f := t.val
  have fn := KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full (fn0_function_l l ft)
  have fg := (r.space f).mpr ⟨t.property,(fn0_of_function_l k fn).mono_target_l ke⟩
  obtain_dep ⟨v, _, fv⟩ := r.values.2.1 f fg
  obtain_dep ⟨A, fa⟩ := h.value_l (gb f fg)
  let φ : Formula 1 2 := Formula.forallMem .newest (rd_entry0_m .newest .newest (.bound 2))
  let ρ (d u : M.Domain) : Env M 2 := ⟨Fin.cases d (fun _ => u), fun _ => d⟩
  have read d u : Formula.satisfies (ρ d u) φ ↔ ∀ i, M.mem i d → Rd_entry_d i i u := by
    simp only [φ, Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have val x (xk : M.mem x κ) : Rd_entry_d x x f := by
    let u : D.Domain := ⟨x,dj_core_ordinal_l Z x (ok.mem xk)⟩
    exact KP.kp_edge_image_l l k Subtype.val im.inj im.full ((id u u).mpr ⟨xk,rfl⟩)
  have tr := h.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (.forallMem _ (rd_entry0_delta_l ..))
    (ρ κ f) (ρ δ A) (Fin.cases move (fun _ => fa))
  exact ⟨v, (s.value v κ).mpr ⟨f, A, fv, fa, (read δ A).mp (tr.mp ((read κ f).mpr val)) κ kd⟩⟩

end Dj_seed_factor_d

end YesMetaZFC.SetTheory.InnerModel
