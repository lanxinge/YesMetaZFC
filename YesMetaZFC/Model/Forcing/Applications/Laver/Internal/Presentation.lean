import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Transport
import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Order

/-! # 两种 Laver 表示的公共接口 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open SetTheory.Ideal

variable (I : kpair_convention_l.Interpretation M)

/-- B 统一采用树干锥或完整树之一。两种表示不在一次力迫中混用。 -/
set_predicate Lv_site_d / lv_site_m (ω J F B R) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Id_ideal_d(ω, J) ∧ Id_nonprincipal_d(ω, J) ∧
    Fseq_space_d(ω, ω, F) ∧
    ((∀ T, T ∈ B ↔ ∃ s, Lt_tree_d(ω, J, F, T, s)) ∨ Lp_family_d(ω, J, F, B)) ∧
    Lv_order_d(B, R)⟫

/-- 下游只使用从树定义证明的条件集结构。不含任何谱假设。 -/
structure View (ω J F B : M.Domain) : Prop where
  zfc : M.Models ZFC
  full_l : M.mem F B
  top : ∀ T, M.mem T B → M.MemberSubset T F
  source : ∃ D, Site I ω J F D ∧ (D = B ∨ ∃ H, Iso M D B H)

variable {I} {ω J F B R κ : M.Domain}

theoremₛ Lv_site_d.order_l (h : Lv_site_d I ω J F B R) : Lv_order_d M B R :=
  h.2.2.2.2.2

theoremₛ Lv_site_d.cones_l (Z : M.Models ZFC) (h : Lv_site_d I ω J F B R) :
    ∃ D, Site I ω J F D := by
  have z := ZFC.models_zf_l Z
  obtain ⟨o, j, n, seq, _⟩ := h
  letₛ D := ⟪T ∈ 𝒫(F) | ∃ s, Lt_tree_d(ω, J, F, T, s)⟫ using I
  exact ⟨D, Z, o, j, n, seq, fun T => (hD T).trans
    ⟨And.right, fun ⟨s, v⟩ => ⟨v.2.1, s, v⟩⟩⟩

theoremₛ Lv_site_d.site_l (Z : M.Models ZFC) (h : Lv_site_d I ω J F B R) :
    View I ω J F B := by
  rcases h.2.2.2.2.1 with a | a
  · have L : Site I ω J F B := ⟨Z, h.1, h.2.1, h.2.2.1, h.2.2.2.1, a⟩
    exact ⟨Z, L.full_l, fun _ m _ y => L.node_l m y, B, L, Or.inl rfl⟩
  · obtain ⟨D, L⟩ := h.cones_l Z
    have sub (P) (m : M.mem P B) : P ⊑ F := by
      obtain ⟨_, v⟩ := (a P).mp m
      exact v.1.1
    obtain ⟨s, r⟩ := L.at_l L.full_l
    obtain ⟨P, v, _, _, e⟩ := L.complete_l L.full_l r
    have m := (a P).mpr ⟨s, v⟩
    have eq := sub_eq_l L.ext (sub P m) (fun i x => (e i).mpr (Or.inl x))
    exact ⟨Z, eq ▸ m, sub, D, L, Or.inr (L.full_iso_l a)⟩

theoremₛ full_presentation_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (j : Id_ideal_d ω J) (n : Id_nonprincipal_d ω J) :
    ∃ F B R, Lv_site_d I ω J F B R ∧ Lp_family_d I ω J F B := by
  have z := ZFC.models_zf_l Z
  obtain ⟨F, seq⟩ := ZF.fseq_space_exists_l I z o ω
  obtain ⟨B, all⟩ := full_family_l z I ω J F
  obtain ⟨R, O⟩ := order_exists_l z B
  exact ⟨F, B, R, ⟨o, j, n, seq, Or.inr all, O⟩, all⟩

theoremₛ cone_presentation_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (o : M.IsOmega ω) (j : Id_ideal_d ω J) (n : Id_nonprincipal_d ω J) :
    ∃ F B R, Lv_site_d I ω J F B R ∧ Site I ω J F B := by
  obtain ⟨F, B, L⟩ := site_exists_l Z I o j n
  obtain ⟨R, O⟩ := order_exists_l L.zf B
  exact ⟨F, B, R, ⟨o, j, n, L.seq, Or.inl L.trees, O⟩, L⟩

namespace View
variable (L : View I ω J F B)
include L

theorem zf : M.Models ZF := ZFC.models_zf_l L.zfc
theorem kp : M.Models KP := ZF.modelsKP L.zf
theorem ext : Extensional M := L.zfc.1
theoremₛ nat_l : M.IsOmega ω := L.source.elim fun _ h => h.1.nat
theorem ord : M.IsOrdinal ω := L.nat_l.isOrdinal L.kp

theoremₛ branch_l {P} (m : M.mem P B) : ∃ C, Lv_fresh_d M B ω ω C P := by
  obtain ⟨D, s, h⟩ := L.source
  obtain ⟨C, c⟩ := s.branch_table_l
  rcases h with rfl | ⟨_, iso⟩
  · exact ⟨C, s.branch_fresh_l c m⟩
  · obtain ⟨Q, q, e⟩ := iso.back _ m
    exact iso.fresh_l L.zf m e (s.branch_fresh_l c q)

theoremₛ no_gap_l {K X C p} (batch : Lc_batches_d I ω K)
    (cover : ∀ i, M.mem i κ → ∃ a, M.mem a K ∧ M.mem i a) :
    ¬ Lv_gap_d M B κ K X C p := by
  intro g
  obtain ⟨D, s, h⟩ := L.source
  rcases h with rfl | ⟨_, iso⟩
  · exact s.no_gap_l batch cover g
  · obtain ⟨H, inv⟩ := iso.reverse_l L.zf
    obtain ⟨T, t, e⟩ := inv.forth _ g.1.1
    obtain ⟨Y, v⟩ := inv.gap_l L.zf t e g
    exact s.no_gap_l batch cover v

theoremₛ spectrum_l (reg : M.IsRegularCardinal I κ) :
    Lv_spectrum_d M B κ ↔ κ = ω := by
  constructor
  · intro f
    obtain ⟨D, s, h⟩ := L.source
    apply (s.spectrum_l reg).mp
    rcases h with rfl | ⟨_, iso⟩
    · exact f
    · obtain ⟨_, inv⟩ := iso.reverse_l L.zf
      exact inv.spectrum_l L.zf f
  · intro e
    subst κ
    obtain ⟨C, c⟩ := L.branch_l L.full_l
    exact ⟨ω, C, F, L.ord, c⟩

end View

end YesMetaZFC.Model.Forcing.Internal.Laver
