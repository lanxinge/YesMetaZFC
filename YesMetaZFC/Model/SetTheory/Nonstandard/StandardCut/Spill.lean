import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.Nonstandard.CutSpill

/-! # 内部隶属良序上的强溢流与欠留 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Model.Nonstandard Model.Nonstandard.Cut
set_option autoImplicit false
universe u
variable {M : Structure.{u}}

local notation "Elt" t:arg => {x // M.mem x t}

noncomputable abbrev mem_lt_l {t : M.Domain} (a b : Elt t) : Prop := M.mem a.val b.val

private theoremₛ min_members_l {t s} (w : M.MembershipWellOrder t) (sub : M.MemberSubset s t)
    {P} (spec : ∀ a : Elt t, M.mem a.val s ↔ P a) : Min_d mem_lt_l P := by
  rintro ⟨b, hb⟩
  obtain_dep ⟨a, ha, hm⟩ := w.least s sub ⟨b.val, (spec b).mpr hb⟩
  have ht := sub a ha
  refine ⟨⟨a, ht⟩, (spec ⟨a, ht⟩).mp ha, fun x hxa hx => ?_⟩
  rcases hm x.val ((spec x).mpr hx) with e | hax
  · exact w.linear.irrefl x.val x.property ((e x.val).mp hxa)
  · exact w.linear.irrefl a ht (w.linear.trans a ht x.val x.property a ht hax hxa)

private theoremₛ min_above_l (S : Sep0_schema_d M) .. (w)
    (s : M.Domain) (a : Elt t) : Min_d mem_lt_l (fun x => mem_lt_l a x ∧ M.mem x.val s) := by
  obtainₛ d, hd := ⟪x ∈ t | ⌜a.val⌝ₛ ∈ x ∧ x ∈ s⟫ via₀ S
  apply min_members_l w (fun x hx => ((hd x).mp hx).1)
  exact fun x => (hd x.val).trans (and_iff_right x.property)

private theoremₛ min_stop_l (S) .. (w s) (b : Elt t) : Min_d mem_lt_l
      (fun a => ∀ x : Elt t, mem_lt_l a x → mem_lt_l x b → ¬ M.mem x.val s) := by
  -- b 的成员还须落在给定载体 t 中，因 t 可以是任意内部隶属良序。
  obtainₛ d, hd := ⟪a ∈ t | ∀ x ∈ ⌜b.val⌝ₛ, x ∈ t → a ∈ x → x ∉ s⟫ via₀ S
  apply min_members_l w (fun x hx => ((hd x).mp hx).1)
  intro a
  rw [hd, and_iff_right a.property]
  exact ⟨fun h x hax hxb => h x.val hxb x.property hax, fun h x hxb hxt hax => h ⟨x, hxt⟩ hax hxb⟩

/-- 任意内部隶属良序的外部截面。两个极小元只由有界分离得到。 -/
theoremₛ mem_spill_iff_l (S) {t : M.Domain} (w)
    {I : Elt t → Prop} (cross : ∀ ⦃a b⦄, I a → ¬ I b → mem_lt_l a b)
    (down : ∀ ⦃a b⦄, mem_lt_l a b → I b → I a) (proper : ∃ b, ¬ I b)
    (prev : ∀ b, ¬ I b → ∃ a, ¬ I a ∧ mem_lt_l a b) (s) :
    Cof_d mem_lt_l I (fun a => M.mem a.val s) ↔ Coi_d mem_lt_l I (fun a => M.mem a.val s) :=
  ⟨Cut.overspill_l cross down prev (fun b _ => min_stop_l S w s b),
    Cut.underspill_l cross proper (fun a _ => min_above_l S w s a)⟩

theoremₛ omega_nonstd_l {ω} (hn : ¬ Omega_std_d ω) : ∃ b : Elt ω, ¬ Std_d b.val :=
  Classical.byContradiction (fun no => hn (fun b hb =>
    Classical.byContradiction (fun nb => no ⟨⟨b, hb⟩, nb⟩)))

/-- KP 给定 ω 后，标准截面两侧的共尾与共初条件等价。 -/
theoremₛ std_spill_iff_l (K : M.Models KP) .. (hw : M.IsOmega ω)
    (hn s) :
    Cof_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => M.mem a.val s) ↔
      Coi_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => M.mem a.val s) := by
  refine mem_spill_iff_l (KP.separation_exists_d K) (hw.membershipWellOrder K) (I := fun a => Std_d a.val)
    (fun {a b} ha hb => ns_above_l K hw b.property hb ha)
    (fun {_ _} h ha => Std_d.down_l K.1 ha h) (omega_nonstd_l hn) ?_ s
  intro b hb
  rcases omega_cases_l K hw b.property with h | ⟨a, ha, hs⟩
  · exact (hb ⟨0, h⟩).elim
  · exact ⟨⟨a, ha⟩, fun na => hb ((std_succ_iff_l K.1 hs).mpr na), hs.predecessor_mem⟩

/-- 对给定谓词，只需这一个谓词在 ω 上有实际的分离见证。 -/
theoremₛ std_spill_of_sep_l (K) {ω : M.Domain} (hw hn) {P : M.Domain → Prop}
    (sep : ∃ s, ∀ a, M.mem a s ↔ M.mem a ω ∧ P a) :
    Cof_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => P a.val) ↔
      Coi_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => P a.val) := by
  obtain ⟨s, hs⟩ := sep
  have e : (fun a : Elt ω => M.mem a.val s) = fun a => P a.val :=
    funext fun a => propext ((hs a.val).trans (and_iff_right a.property))
  simpa only [e] using std_spill_iff_l K hw hn s

/-- KP 中任意带参数的 Δ₀ 公式可先分离成 ω 上的内部子集。 -/
theoremₛ std_d0_spill_iff_l (K) .. (hw hn) {n} (φ : Delta0UnarySchema n) (ρ : Env M n) :
    Cof_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => φ.toUnarySchema.denote ρ a.val) ↔
      Coi_d mem_lt_l (fun a : Elt ω => Std_d a.val) (fun a => φ.toUnarySchema.denote ρ a.val) := by
  balance [std_spill_of_sep_l, KP.separation_exists_d]

end YesMetaZFC.SetTheory.Internal
