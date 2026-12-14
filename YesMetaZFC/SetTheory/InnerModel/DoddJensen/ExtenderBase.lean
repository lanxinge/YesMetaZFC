import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureExternalWF

/-! # 迭代箭头给出的单坐标测试
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ X A δ Y B j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只保留下方层、传递目标、有界初等性和被搬运的指标。 -/
structure Dj_base_d (k : M.Models KP) (κ X A δ Y B j : M.Domain) : Prop where
  level : Ra_level_d A X
  trans : M.TransitiveSet Y
  graph : ∃ c R d S, ∃ sx : Spred_d (kp_pair_l k) c X A R, ∃ sy : Spred_d (kp_pair_l k) d Y B S,
    Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1
  move : Rd_entry_d κ δ j

theoremₛ Dj_history_d.base_l {D H U α L Q G K' V i n c R d S}
    (h : Dj_history_d k D H U α L Q G K' V)
    (si : Dj_at_d Q K' V i κ X A c R) (sn : Dj_at_d Q K' V n δ Y B d S)
    (ij : It_map_d G i n j) :
    ∃ P T, Dj_base_d k κ X P δ Y T j := by
  obtain_dep ⟨st, P, src⟩ := h.stages i κ X A c R si
  obtain_dep ⟨en, T, dst⟩ := h.stages n δ Y B d S sn
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨_, _, ly⟩ := en.level
  have m := (h.elementary_l Z).arrows i n j c X P R d Y T S ij si.2.2.1 sn.2.2.1 src.2 dst.2
  exact ⟨P, T, ⟨a, oa, ja_value_trace_l K oa lx src.1⟩, ja_value_trans_l K ly,
    ⟨c, R, d, S, src.2, dst.2, m.s0_l I⟩, h.critical i n j κ δ ij si.1 sn.1⟩

/-- 在坐标 ξ 处判为真，指某个在 ξ 处命中的原层集合逐点保证该断言。
这里的断言可以是背景中的任意外部条件。 -/
def Dj_at_seed_d (j ξ : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ U V, Rd_entry_d U V j ∧ M.mem ξ V ∧ ∀ x, M.mem x U → P x

theoremₛ Dj_at_seed_d.mono_l {ξ} {P Q}
    (p : Dj_at_seed_d j ξ P) (le : ∀ x, P x → Q x) : Dj_at_seed_d j ξ Q := by
  obtain_dep ⟨U, V, uv, hit, all⟩ := p
  exact ⟨U, V, uv, hit, fun x hx => le x (all x hx)⟩

namespace Dj_base_d
variable (s : Dj_base_d k κ X A δ Y B j)
include s

theoremₛ inject_l : M.IsSetInjectionFromTo I j X Y := by
  obtain_dep ⟨_, _, _, _, _, _, m⟩ := s.graph
  exact m.inject

theoremₛ closed_l : Rd_closed_d X := by
  obtain_dep ⟨_, oa, lx⟩ := s.level
  exact (ja_value_closed_l K oa lx).1

theoremₛ delta_l {n} {p} (dp : p.IsDelta0) (cp : p.FreeClosed)
    (ρ η : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  obtain_dep ⟨_, _, _, _, sx, sy, m⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  exact m.base_l I k sx sy (ja_value_trans_l K lx) s.trans dp cp ρ η par

theoremₛ separate_l {U V} (uv : Rd_entry_d U V j)
    {n} (φ : Delta0UnarySchema n) (ρ η par) :
    ∃ P T, Rd_entry_d P T j ∧
      (∀ x, M.mem x P ↔ M.mem x U ∧ φ.denote ρ x) ∧ (∀ y, M.mem y T ↔ M.mem y V ∧ φ.denote η y) := by
  obtain_dep ⟨_, _, _, _, sx, sy, m⟩ := s.graph
  obtain_dep ⟨_, oa, lx⟩ := s.level
  obtain_dep ⟨P, px, read⟩ := ja_separation_l Z oa lx (m.inject.1.input_mem_of_pairMember uv)
    φ ρ (fun i => m.inject.1.input_mem_of_pairMember (par i))
  obtain_dep ⟨T, _, pt⟩ := m.inject.1.2.2 P px
  exact ⟨P, T, pt, read, (m.separates_l I k sx sy (ja_value_trans_l K lx) s.trans φ ρ η par pt uv).mp read⟩

theoremₛ principal_l {ξ} (xd : M.mem ξ δ) : Dj_at_seed_d j ξ (fun i => M.mem i κ) :=
  ⟨κ, δ, s.move, xd, fun _ h => h⟩

theoremₛ inter_l .. {P Q}
    (p) (q : Dj_at_seed_d j ξ Q) :
    Dj_at_seed_d j ξ (fun i => P i ∧ Q i) := by
  obtain_dep ⟨U, V, uv, xv, left⟩ := p
  obtain_dep ⟨W, T, wt, xt, right⟩ := q
  let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  obtain_dep ⟨L, R, lr, src, dst⟩ := s.separate_l Z uv φ ⟨fun _ => W, fun _ => W⟩
    ⟨fun _ => T, fun _ => T⟩ (fun _ => wt)
  refine ⟨L, R, lr, (dst ξ).mpr ⟨xv, ?_⟩, ?_⟩
  · simpa only [φ, schema_read, Formula.satisfies_mem_iff] using! xt
  · intro i il
    obtain ⟨iu, iw⟩ := (src i).mp il
    exact ⟨left i iu, right i (by simpa only [φ, schema_read, Formula.satisfies_mem_iff] using! iw)⟩

theoremₛ witness_l .. (p) : ∃ i, P i := by
  obtain_dep ⟨U, V, uv, xv, all⟩ := p
  let φ : Formula 1 1 := Formula.existsMem .newest .truth
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have read x : Formula.satisfies (ρ x) φ ↔ ∃ i, M.mem i x := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true]
    rfl
  have abs := s.delta_l Z (p := φ) (.existsMem _ .truth) (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (ρ U) (ρ V) (fun _ => uv)
  obtain_dep ⟨i, iu⟩ := (read U).mp (abs.mpr ((read V).mpr ⟨ξ, xv⟩))
  exact ⟨i, all i iu⟩

end Dj_base_d

end YesMetaZFC.SetTheory.InnerModel
