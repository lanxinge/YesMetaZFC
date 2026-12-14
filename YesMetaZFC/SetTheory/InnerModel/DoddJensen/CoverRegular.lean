import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenability

/-! # 临界点上没有遗漏关系时的正则性

K 中若有从较短序数到临界点的共尾函数，其图在原像中。图的像逐项
不变，却必须越过临界点，矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω

variable (e : Extensional M) in
set_predicate Dj_unbound_d / dj_unbound_m (α κ f) in M using e :=
  ⟪∀ x ∈ κ, ∃ i ∈ α, ∃ y ∈ κ, rd_entry0_sat_l(i,y,f) ∧ x ∈ y⟫

private theoremₛ dj_unbound_delta_l {n} (a d f : Term n) : (dj_unbound_m a d f).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

namespace Dj_lift_d
variable (hw : M.IsOmega ω) (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
  (sq : M.IsCartesianProduct I Q κ κ) (agree : Dj_agree_d k ω κ Q A)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw h sq agree

private theoremₛ bounded_l {α f} (ak : M.mem α κ) (hf : Dj_core_d k ω f)
    (ff : M.IsSetFunctionFromTo I f α κ) : ¬ Dj_unbound_d α κ f := by
  have fq : M.MemberSubset f Q := by
    intro p pf
    obtain_dep ⟨i, y, pair⟩ := ff.1.1 p pf
    have iy : Rd_entry_d i y f := ⟨p, pair, pf⟩
    exact (sq p).mpr ⟨i, h.limit.1.transitive α ak i (ff.input_mem_of_pairMember iy),
      y, ff.output_mem_of_pairMember iy, pair⟩
  have m := h.toLr_map_d
  obtain_dep ⟨F, fj⟩ := m.value_l (h.subLevel f (agree f hf (.inr fq)))
  let ρ (a g : M.Domain) : Env M 3 := ⟨Fin.cases α (Fin.cases a (fun _ => g)), fun _ => α⟩
  let φ := dj_unbound_m (.newest : Term 3) (.bound 1) (.bound 2)
  have read a g : Formula.satisfies (ρ a g) φ ↔ Dj_unbound_d α a g := dj_unbound_sat_l Z.1 ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (dj_unbound_delta_l ..)
    (ρ κ f) (ρ δ F) (Fin.cases (h.fixed α ak) (Fin.cases h.move (fun _ => fj)))
  intro un
  obtain_dep ⟨i, ia, y, yd, iy, ky⟩ := (read δ F).mp (eq.mp ((read κ f).mpr un)) κ h.upper
  obtain_dep ⟨x, xk, ix⟩ := ff.2.2 i ia
  have ii := h.fixed i (h.limit.1.transitive α ak i ia)
  have ix' := (m.entry_l Z hw ii (h.fixed x xk) fj).mp ix
  obtain_dep ⟨_, _, _, _, _, tv, src, dst, map, _⟩ := m.graph
  have fn := (map.function_l Z hw m.trans tv src dst (h.fixed α ak) h.move fj).mp (fn0_of_function_l k ff)
  have same := fn.2.2 i ia y yd x ((fn.bound_l ix').2) iy ix'
  exact KP.mem_irrefl_d k κ (h.limit.1.transitive x xk κ (same ▸ ky))

omit h sq agree in
theoremₛ core_regular_l {d} (lim' : M.IsLimitOrdinal d.val)
    (bound : ∀ {a f}, M.mem a d.val → Dj_core_d k ω f → M.IsSetFunctionFromTo I f a d.val →
      ¬ Dj_unbound_d a d.val f) : D.IsRegularCardinal J d := by
  have im := dj_core_inner_l Z ω
  have lim : D.IsLimitOrdinal d := (KP.kp_limit_image_l l k e im.inj im.full).mpr lim'
  have impossible {a f : D.Domain} (ad : D.mem a d) (fn : D.IsSetFunctionFromTo J f a d)
      (cof : ∀ x, D.mem x d → ∃ i, D.mem i a ∧ ∃ y, D.mem y d ∧ Rd_entry_d i y f ∧ D.mem x y) :
      False := by
    have ff := KP.kp_function_from_to_image_l l k e im.inj im.full fn
    apply bound ad f.property ff
    intro x xk
    obtain_dep ⟨i, ia, y, yd, iy, xy⟩ := cof ⟨x, d.property.transitive_l Z xk⟩ xk
    exact ⟨i.val, ia, y.val, yd, KP.kp_edge_image_l l k e im.inj im.full iy, xy⟩
  refine ⟨⟨lim.1, ?_⟩, lim.hasCofinalOrdinalSequence_self W J, ?_⟩
  · rintro a ad ⟨f, bij⟩
    apply impossible ad bij.1.1
    intro x xd
    obtain_dep ⟨y, yd, xy⟩ := lim.2.2 x xd
    obtain_dep ⟨i, ia, iy⟩ := bij.2 y yd
    exact ⟨i, ia, y, yd, iy, xy⟩
  · rintro a ⟨f, seq⟩
    rcases KP.ordinal_trichotomy_l l lim.1 seq.isIncreasing.1.1.1 with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exfalso
      apply impossible gt seq.isSetFunctionFromTo
      intro x xd
      obtain_dep ⟨R, ran, un⟩ := seq.isLimit.2.2
      obtain_dep ⟨y, yr, xy⟩ := (un x).mp xd
      obtain_dep ⟨i, iy⟩ := (ran y).mp yr
      have fn := seq.isSetFunctionFromTo
      exact ⟨i, fn.input_mem_of_pairMember iy, y, fn.output_mem_of_pairMember iy, iy, xy⟩

theoremₛ regular_l : D.IsRegularCardinal J ⟨κ, dj_core_ordinal_l Z κ h.limit.1⟩ :=
  core_regular_l Z hw h.limit (fun a b => h.bounded_l Z hw sq agree a b)

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
