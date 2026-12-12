import YesMetaZFC.Model.SetTheory.Internal.SigmaOneProgram
import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.Model.SetTheory.Internal.FiniteSubsetImage

/-! # 内部 Σ₁ 公式码的绝对性

有限程序和两份语法标记集都沿同一成员满嵌入回拉。原子、布尔行、带界存在行
和无界存在前缀逐一保留，因此判断的是模型内全部合法代码。
-/

namespace YesMetaZFC.SetTheory.Internal
open InnerModel Model.Forcing.Internal
universe u v
section
variable {M : Structure.{u}} {N : Structure.{v}} (k : M.Models KP) (l : N.Models KP)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
include k l ei full

private theorem sb_at_image_l {ω n F r : M.Domain} (hF : Sfm_d I ω n F) {a b : N.Domain} (j : Nat) :
    Sb_at_d J j (e F) (e r) a b ↔ ∃ x y, Sb_at_d I j F r x y ∧ e x = a ∧ e y = b := by
  have op {c x y} : Sop_d I j c x y ↔ Sop_d J j (e c) (e x) (e y) :=
    YesMetaZFC.SetTheory.Internal.image_sop_l e ei full k l j c x y
  constructor
  · rintro ⟨c, rc, p, o, ho, hp, hc⟩
    obtain_dep ⟨r₀, c₀, rd, er, rfl⟩ := (image_entries_l e full hF.2.1.2.1.1 _ _).mp rc
    obtain rfl := ei er
    have component {q : M.Domain} {a b : N.Domain} (h : KPair_d N (e q) a b) :
        ∃ x y, e x = a ∧ e y = b := by
      obtain_dep ⟨A, hA, ha⟩ := (kpair_union_l N h a).mpr (.inl rfl)
      obtain_dep ⟨B, hB, hb⟩ := (kpair_union_l N h b).mpr (.inr rfl)
      obtain_dep ⟨A₀, _, rfl⟩ := (full q A).mp hA
      obtain_dep ⟨B₀, _, rfl⟩ := (full q B).mp hB
      obtain_dep ⟨x, _, hx⟩ := (full A₀ a).mp ha
      obtain_dep ⟨y, _, hy⟩ := (full B₀ b).mp hb
      exact ⟨x, y, hx, hy⟩
    obtain_dep ⟨_, p₀, _, rfl⟩ := component hc
    obtain_dep ⟨x, y, rfl, rfl⟩ := component hp
    exact ⟨x, y, ⟨c₀, rd, op.mpr ⟨e p₀, o, ho, hp, hc⟩⟩, rfl, rfl⟩
  · rintro ⟨x, y, ⟨c, rc, h⟩, rfl, rfl⟩
    exact ⟨e c, (image_entry_iff_l e ei full (KP.exists_pair k) l.1 _ _ _).mp rc, op.mp h⟩

theorem ss1_roots_image_l {ω n F T U : M.Domain} (hF : Sfm_d I ω n F) :
    Ss1_roots_d I F n T U ↔ Ss1_roots_d J (e F) (e n) (e T) (e U) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have pull {r : M.Domain} {i j : N.Domain} (d : Nat) := sb_at_image_l k l e ei full hF (r := r) (a := i) (b := j) d
  have at_ {r i j : M.Domain} (d : Nat) : Sb_at_d I d F r i j ↔ Sb_at_d J d (e F) (e r) (e i) (e j) := by
    rw [pull d]
    exact ⟨fun h => ⟨i, j, h, rfl, rfl⟩, fun ⟨_, _, h, hi, hj⟩ => ei hi ▸ ei hj ▸ h⟩
  have subset {a b : M.Domain} := image_subset_iff_l e ei full (a := a) (b := b)
  constructor
  · intro h
    refine ⟨⟨subset.mpr h.1.1, ?_⟩, subset.mpr h.2.1, ?_⟩
    · intro r hr
      obtain_dep ⟨s, hs, rfl⟩ := (full T r).mp hr
      rcases h.1.2 s hs with ⟨i, j, a⟩ | ⟨i, j, a⟩ | ⟨i, hi, j, hj, a⟩ | ⟨i, j, q, hq, ij, qr, b, p, a, ⟨f, g, c, d, m⟩, ⟨x, y, w, f', g', c', d'⟩⟩
      · exact .inl ⟨e i, e j, (at_ 0).mp a⟩
      · exact .inr (.inl ⟨e i, e j, (at_ 1).mp a⟩)
      · exact .inr (.inr (.inl ⟨e i, mem.mpr hi, e j, mem.mpr hj, (at_ 2).mp a⟩))
      · exact .inr (.inr (.inr ⟨e i, e j, e q, mem.mpr hq, fun eq => ij (ei eq), mem.mpr qr, e b, e p,
          (at_ 3).mp a, ⟨e f, e g, (at_ 2).mp c, (at_ 2).mp d, (at_ 2).mp m⟩,
          ⟨e x, e y, e w, (at_ 0).mp f', (at_ 2).mp g', (at_ 1).mp c', (at_ 2).mp d'⟩⟩))
    · intro r hr
      obtain_dep ⟨s, hs, rfl⟩ := (full U r).mp hr
      exact (h.2.2 s hs).elim (fun a => .inl (mem.mpr a)) (fun ⟨i, q, hq, a⟩ =>
        .inr ⟨e i, e q, mem.mpr hq, (at_ 3).mp a⟩)
  · intro h
    refine ⟨⟨subset.mp h.1.1, ?_⟩, subset.mp h.2.1, ?_⟩
    · intro r hr
      rcases h.1.2 (e r) (mem.mpr hr) with ⟨i, j, a⟩ | ⟨i, j, a⟩ | ⟨i, hi, j, hj, a⟩ | ⟨i, j, q, hq, ij, qr, b, p, a, ⟨f, g, c, d, m⟩, ⟨x, y, w, f', g', c', d'⟩⟩
      · obtain_dep ⟨i₀, j₀, a₀, _, _⟩ := (pull 0).mp a
        exact .inl ⟨i₀, j₀, a₀⟩
      · obtain_dep ⟨i₀, j₀, a₀, _, _⟩ := (pull 1).mp a
        exact .inr (.inl ⟨i₀, j₀, a₀⟩)
      · obtain_dep ⟨i₀, j₀, a₀, rfl, rfl⟩ := (pull 2).mp a
        exact .inr (.inr (.inl ⟨i₀, mem.mp hi, j₀, mem.mp hj, a₀⟩))
      · obtain_dep ⟨i₀, b₀, a₀, rfl, rfl⟩ := (pull 3).mp a
        obtain_dep ⟨f₀, g₀, m₀, rfl, rfl⟩ := (pull 2 (r := b₀)).mp m
        obtain_dep ⟨p₀, _, _, rfl, _⟩ := (pull 2 (r := f₀)).mp c
        obtain_dep ⟨q₀, hq₀, rfl⟩ := (full T q).mp hq
        obtain_dep ⟨y₀, w₀, d₀, rfl, rfl⟩ := (pull 2 (r := p₀)).mp d'
        obtain_dep ⟨x₀, _, _, rfl, _⟩ := (pull 2 (r := y₀)).mp g'
        obtain_dep ⟨_, j₀, _, _, rfl⟩ := (pull 1 (r := w₀)).mp c'
        exact .inr (.inr (.inr ⟨i₀, j₀, q₀, hq₀, fun eq => ij (congrArg e eq), mem.mp qr, b₀, p₀, a₀,
          ⟨f₀, g₀, (at_ 2).mpr c, (at_ 2).mpr d, m₀⟩,
          ⟨x₀, y₀, w₀, (at_ 0).mpr f', (at_ 2).mpr g', (at_ 1).mpr c', d₀⟩⟩))
    · intro r hr
      rcases h.2.2 (e r) (mem.mpr hr) with h | ⟨i, q, hq, a⟩
      · exact .inl (mem.mp h)
      · obtain_dep ⟨i₀, q₀, a₀, rfl, rfl⟩ := (pull 3).mp a
        exact .inr ⟨i₀, q₀, mem.mp hq, a₀⟩

theorem image_ss1_formula_l {ω a n F r : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (h : Ss1_formula_d I ω a n F r) : Ss1_formula_d J (e ω) (e a) (e n) (e F) (e r) := by
  obtain_dep ⟨⟨code, pg, hr⟩, T, U, labels, hU⟩ := h
  exact ⟨⟨image_kpair_l e full code, (image_sfm_kp_l e ei full k l hw hw').mp pg, (image_member_l e ei full).mpr hr⟩,
    e T, e U, (ss1_roots_image_l k l e ei full pg).mp labels, (image_member_l e ei full).mpr hU⟩

end

variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
include Z W ei full

theorem image_ss1_formula_pull_l {ω : M.Domain} {a n F r : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (h : Ss1_formula_d J (e ω) a n F r) :
    ∃ a₀ n₀ F₀ r₀, Ss1_formula_d I ω a₀ n₀ F₀ r₀ ∧ e a₀ = a ∧ e n₀ = n ∧ e F₀ = F ∧ e r₀ = r := by
  obtain_dep ⟨⟨code, pg, hr⟩, T, U, labels, hU⟩ := h
  obtain_dep ⟨n₀, F₀, pg₀, rfl, rfl⟩ := image_sfm_pull_l e ei full Z W hw hw' pg
  obtain_dep ⟨r₀, hr₀, rfl⟩ := (full n₀ r).mp hr
  obtain_dep ⟨T₀, _, rfl⟩ := image_finite_subset_pull_l Z W e ei full hw hw' pg₀.1 labels.1.1
  obtain_dep ⟨U₀, _, rfl⟩ := image_finite_subset_pull_l Z W e ei full hw hw' pg₀.1 labels.2.1
  obtain_dep ⟨a₀, aF⟩ := I.total F₀ r₀
  exact ⟨a₀, n₀, F₀, r₀, ⟨⟨aF, pg₀, hr₀⟩, T₀, U₀, (ss1_roots_image_l k l e ei full pg₀).mpr labels,
    (image_member_l e ei full).mp hU⟩, kpair_unique_l N W.1 (image_kpair_l e full aF) code, rfl, rfl, rfl⟩

end YesMetaZFC.SetTheory.Internal
