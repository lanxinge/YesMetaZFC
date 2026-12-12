import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelative
import YesMetaZFC.Model.Forcing.Ground.Regularity

/-! # 鼠模型比较顺序的绝对性

两边在同一正则基数上取得相同的迭代模型。各自的闭无界滤子在该层上有
同一个测度迹，故比较用的 Jensen 高度、生成界及参数像皆一致。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u v

theorem Dj_mouse1_d.ordinal_size_l {M : Structure.{u}} (Z : M.Models ZF) {ω D X U : M.Domain}
    (m : Dj_mouse1_d (ZF.modelsKP Z) ω D X U) :
    ∃ μ, M.IsOrdinal μ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X μ := by
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_, _, _, _, _, gen⟩ := m
  obtain_dep ⟨_, _, _, _, _, _, _, _, ob, hR, _, _⟩ := gen
  have order := (ra_order_coherence_l K ob hR).2.1
  obtain_dep ⟨μ, type, _⟩ := ZF.wellOrderType_existsUnique Z I order
  obtain ⟨f, hf⟩ := type.equinumerous Z I order
  exact ⟨μ, type.isOrdinal Z I order, f, hf.1⟩

private theorem dj_shared_level_l {M : Structure.{u}} {N : Structure.{v}} (K : N.Models KPi)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {F β Y U : M.Domain} {P : N.Domain} (ob : N.IsOrdinal (e β))
    (uc : Ra_cut_d F Y U) (hp : Ra_cut_d P (e Y) (e U)) (lev : Ja_value_d F β Y) :
    Ja_value_d P (e β) (e Y) := by
  have hf := uc.image_l e ei full
  exact ja_value_congr_l K ob (lev.image_l e ei full) (fun y hy =>
    ⟨fun h => (hp.1 y (hf.2 y hy h)).2, fun h => (hf.1 y (hp.2 y hy h)).2⟩)

namespace Im_d
variable {M : Structure.{u}} {N : Structure.{v}} {e : N.Domain → M.Domain}
  (inner : Im_d (M := M) (N := N) e) (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
include inner W Z

private theorem dj_key_agrees_l {o κ F d x u : N.Domain} {P a ρ p : M.Domain}
    (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (stage : Dj_compare_stage_d k (e o) (e κ) P) (stage₀ : Dj_compare_stage_d l o κ F)
    (m : Dj_mouse1_d l o d x u) (h : Dj_key_d k (e o) (e κ) P (e d) (e x) (e u) a ρ p) :
    ∃ b σ q, Dj_key_d l o κ F d x u b σ q ∧ e b = a ∧ e σ = ρ ∧ e q = p := by
  have ei := inner.inj
  have full := inner.full
  have entry {f i j : N.Domain} := image_entry_iff_l e ei full (KP.exists_pair l) k.1 i j f
  obtain_dep ⟨α, L, Q, G, K, V, suc, hist⟩ := m.2.1.at_l stage₀.2.1.isCardinal.1
  have out := hist.image_l l k e ei full
  have hκ := (image_member_l e ei full).mpr suc.predecessor_mem
  have fixed : Dj_index_value_d k (e d) (e x) (e u) (e κ) (e κ) := by
    obtain_dep ⟨_, _, _, _, β, L', Q', G', K', V', _, _, _, _, _, _, _, s, r, _, _, at', _, _, _⟩ := h
    exact ⟨β, L', Q', G', K', V', s, r, at'.1⟩
  have fixed₀ := (hist.index_value_iff_l W suc.predecessor_mem).mpr
    (entry.mpr ((out.index_value_iff_l Z hκ).mp fixed))
  obtain_dep ⟨b, σ, q, h₀⟩ := m.fixed_key_l W ho stage₀.1 stage₀.2.1 stage₀.2.2 fixed₀
  have lift : Dj_key_d k (e o) (e κ) P (e d) (e x) (e u) (e b) (e σ) (e q) := by
    obtain_dep ⟨ob, fin, ord, t, β, L', Q', G', K', V', z, f, Y, U, c, R, std, s, rec, zero, iz, at', qt, uc, level⟩ := h₀
    have H := ((dj_history0_iff_l l).mp rec).image_l l k e ei full
    have at₁ : Dj_at_d (e Q') (e K') (e V') (e κ) (e κ) (e Y) (e U) (e c) (e R) :=
      ⟨entry.mp at'.1, entry.mp at'.2.1, entry.mp at'.2.2.1,
        (smdl0_iff_l k).mpr (image_smdl_l e ei full l k ((smdl0_iff_l l).mp at'.2.2.2))⟩
    have cut : Ra_cut_d P (e Y) (e U) := H.club_trace_l Z hw stage.1 stage.2.1 stage.2.1.isLimitOrdinal at₁ stage.2.2
    have ob₁ : M.IsOrdinal (e b) := (KP.kp_ord_image_l l k e ei full (a := b)).mp ob
    have level₁ : InnerModel.Ja_value_d P (e b) (e Y) :=
      dj_shared_level_l (M := N) (N := M) K₀ e ei full (F := F) (β := b) (Y := Y) (U := U) (P := P)
        ob₁ uc cut level
    refine ⟨ob₁, (image_finite_set_iff_l W Z e ei full ho hw).mp fin, ?_, e t, e β, e L', e Q', e G', e K', e V',
      e z, e f, e Y, e U, e c, e R, inner.dj_std_l W Z ho hw std, (image_successor_iff_l l k.1 e ei full).mp s,
      (dj_history0_iff_l k).mpr H, ?_, (it_map_image_l l k e ei full).mp iz, at₁, entry.mp qt, cut, level₁⟩
    · intro y hy
      obtain_dep ⟨v, hv, rfl⟩ := (full q y).mp hy
      exact (KP.kp_ord_image_l l k e ei full).mp (ord v hv)
    · intro y hy
      obtain_dep ⟨v, hv, _⟩ := (full z y).mp hy
      exact zero v hv
  obtain ⟨eb, eσ, eq⟩ := lift.unique_l Z h
  exact ⟨b, σ, q, h₀, eb, eσ, eq⟩

/-- 同一对鼠模型的比较在包含它们的传递内模型中绝对。 -/
theorem dj_lt_l (C : M.Models ZFC) {o s t : N.Domain}
    (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (hs : Dj_mouse_code_d l o s) (ht : Dj_mouse_code_d l o t) :
    Dj_mouse_lt_d l o s t ↔ Dj_mouse_lt_d k (e o) (e s) (e t) := by
  have ei := inner.inj
  have full := inner.full
  have mem {a b : N.Domain} := image_member_l e ei full (a := a) (b := b)
  obtain_dep ⟨d, x, u, sx, m⟩ := hs
  obtain_dep ⟨d', x', u', tx, n⟩ := ht
  obtain_dep ⟨μ, oμ, size⟩ := m.ordinal_size_l W
  obtain_dep ⟨ν, oν, size'⟩ := n.ordinal_size_l W
  obtain_dep ⟨A, hA⟩ := KP.exists_pair k (e s) (e t)
  have fam a (ha : M.mem a A) : Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l C)) (e o) a :=
    ((hA a).mp ha).elim
      (fun eq => eq.symm ▸ (inner.dj_mouse_l W Z ho hw).mp ⟨d, x, u, sx, m⟩)
      (fun eq => eq.symm ▸ (inner.dj_mouse_l W Z ho hw).mp ⟨d', x', u', tx, n⟩)
  have oa := (KP.kp_ord_image_l l k e ei full).mp oμ
  have ob := (KP.kp_ord_image_l l k e ei full).mp oν
  obtain_dep ⟨δ, oδ, aδ, bδ⟩ : ∃ δ, M.IsOrdinal δ ∧ M.mem (e μ) δ ∧ M.mem (e ν) δ := by
    rcases KP.ordinal_trichotomy_l k oa ob with eq | ab | ba
    · obtain_dep ⟨δ, oδ, suc⟩ := KP.ordinal_successor_l k ob
      exact ⟨δ, oδ, eq.symm ▸ suc.predecessor_mem, suc.predecessor_mem⟩
    · obtain_dep ⟨δ, oδ, suc⟩ := KP.ordinal_successor_l k ob
      exact ⟨δ, oδ, oδ.transitive _ suc.predecessor_mem _ ab, suc.predecessor_mem⟩
    · obtain_dep ⟨δ, oδ, suc⟩ := KP.ordinal_successor_l k oa
      exact ⟨δ, oδ, suc.predecessor_mem, oδ.transitive _ suc.predecessor_mem _ ba⟩
  obtain_dep ⟨b, P, hδ, stage, keys⟩ := dj_family_comparison_l C hw oδ fam
  obtain_dep ⟨κ, rfl⟩ := inner.ord b stage.2.1.isCardinal.1
  have reg := image_regular_down_l W Z e ei full (κ := κ) stage.2.1
  obtain_dep ⟨F, hF⟩ := oc_club_filter_exists_l W κ
  have stage₀ : Dj_compare_stage_d l o κ F := ⟨mem.mp stage.1, reg, hF⟩
  have read {v D X U ζ : N.Domain} (vD : Rd_triple_d v D X U) (mv : Dj_mouse1_d l o D X U)
      (bound : M.mem (e ζ) δ) (sv : N.CardinalLessOrEqual (kp_pair_l l) X ζ) (hv : M.mem (e v) A) :
      ∃ j j₀ a r p, ∃ a₀ r₀ p₀ : N.Domain, Dj_mouse_key_d k (e o) (e κ) P (e v) j ∧
        Dj_mouse_key_d l o κ F v j₀ ∧ Rd_triple_d j a r p ∧ Rd_triple_d j₀ a₀ r₀ p₀ ∧
        e a₀ = a ∧ e r₀ = r ∧ e p₀ = p := by
    obtain_dep ⟨j, h⟩ := keys _ hv
    have saved := h
    obtain_dep ⟨D', X', U', cv, _, _, a, r, p, jv, kv⟩ := h
    have image : Rd_triple_d (e v) (e D) (e X) (e U) := by
      obtain_dep ⟨w, wx, vw⟩ := vD
      exact ⟨e w, image_kpair_l e full wx, image_kpair_l e full vw⟩
    obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l cv image
    obtain_dep ⟨a₀, r₀, p₀, k₀, ea, er, ep⟩ := dj_key_agrees_l inner W Z ho hw stage stage₀ mv kv
    obtain_dep ⟨j₀, jv₀⟩ := pc_triple_exists_l l a₀ r₀ p₀
    have small : N.mem ζ κ := mem.mp (stage.2.1.isCardinal.1.transitive δ hδ _ bound)
    exact ⟨j, j₀, a, r, p, a₀, r₀, p₀, saved, ⟨D, X, U, vD, mv, ⟨ζ, small, sv⟩, a₀, r₀, p₀, jv₀, k₀⟩,
      jv, jv₀, ea, er, ep⟩
  obtain_dep ⟨i, i₀, a, r, p, a₀, r₀, p₀, sk, sk₀, si, si₀, rfl, rfl, rfl⟩ :=
    read sx m aδ size ((hA (e s)).mpr (.inl rfl))
  obtain_dep ⟨j, j₀, b', r', p', b₀, r₁, p₁, tk, tk₀, tj, tj₀, rfl, rfl, rfl⟩ :=
    read tx n bδ size' ((hA (e t)).mpr (.inr rfl))
  have agree : Dj_key_lt_d a₀ r₀ p₀ b₀ r₁ p₁ ↔ Dj_key_lt_d (e a₀) (e r₀) (e p₀) (e b₀) (e r₁) (e p₁) :=
    or_congr mem.symm (and_congr ei.eq_iff.symm
      (or_congr mem.symm (and_congr ei.eq_iff.symm (Op_lt_d.image_iff_l e ei full (p := p₀) (q := p₁)).symm)))
  exact (dj_mouse_lt_iff_l W stage₀ sk₀ tk₀).trans ((dj_tuple_lt_read_l si₀ tj₀).trans
    (agree.trans ((dj_tuple_lt_read_l si tj).symm.trans (dj_mouse_lt_iff_l Z stage sk tk).symm)))

end Im_d
end YesMetaZFC.SetTheory.InnerModel
