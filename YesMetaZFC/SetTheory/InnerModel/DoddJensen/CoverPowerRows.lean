import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerCollapse

/-! # 坍塌值与代表函数之间的精确对应
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y V j G p : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
open FilterZF

/-- 直接以代表函数给传递超幂编号，保留逐点隶属和常值图的读法。 -/
structure Dj_rows_d (p : M.Models KP) (ω κ X V Y j G q : M.Domain) : Prop where
  space : ∀ f, M.mem f G ↔ Dj_core_d p ω f ∧ Fn0_d κ X f
  values : Fn0_d G Y q
  onto : ∀ y, M.mem y Y → ∃ f, Rd_entry_d f y q
  equal : ∀ {f g x y}, Rd_entry_d f x q → Rd_entry_d g y q → (x = y ↔ Rp_eq_d X V f g)
  member : ∀ {f g x y}, Rd_entry_d f x q → Rd_entry_d g y q →
    (M.mem x y ↔ ∃ A, M.mem A V ∧ Dj_pointwise_d A X X f g)
  constant : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ f, Rs_const_d κ x f ∧ Rd_entry_d f y q

theoremₛ Dj_up_d.rows_l (base : Base_d κ V) (up : Dj_up_d k ω κ X V Y j) :
    ∃ G q, Dj_rows_d k ω κ X V Y j G q := by
  obtain_dep ⟨c, R, d, G, u, B, T, F, src, ⟨space, model⟩, iso, read⟩ := up.data
  obtainₛ q, fn, comp := ⟪F ∘ u⟫ via model.map.projection, (fn0_function_l k iso.function)
  have rep f x : Rd_entry_d f x q ↔ Dj_real_rep_d u F f x :=
    (comp f x).trans ⟨fun h => h.2, fun ⟨b, fb, bx⟩ => ⟨model.map.projection.input_mem_of_pairMember fb, b, fb, bx⟩⟩
  refine ⟨G, q, space, fn0_of_function_l k fn, ?_, ?_, ?_, ?_⟩
  · intro y yy
    obtain_dep ⟨b, bb, by'⟩ := iso.onto y yy
    obtain_dep ⟨f, fb⟩ := (model.map.range b).mp bb
    exact ⟨f, (rep f y).mpr ⟨b, fb, by'⟩⟩
  · intro f g x y fx gy
    obtain_dep ⟨a, fa, ax⟩ := (rep f x).mp fx
    obtain_dep ⟨b, gb, by'⟩ := (rep g y).mp gy
    refine Iff.trans ?_ (rp_kernel_l I Z.1 base model.map fa gb)
    exact ⟨fun eq => (iso.bijection_l k).1.2 a b y (eq ▸ ax) by',
      fun eq => (fn0_function_l k iso.function).1.2 b x y (eq ▸ ax) by'⟩
  · intro f g x y fx gy
    obtain_dep ⟨a, fa, ax⟩ := (rep f x).mp fx
    obtain_dep ⟨b, gb, by'⟩ := (rep g y).mp gy
    obtain ⟨ab, xx⟩ := iso.function.bound_l ax
    obtain ⟨bb, yy⟩ := iso.function.bound_l by'
    refine (iso.member a ab b bb x xx y yy ax by').symm.trans
      ((model.relation f g a b fa gb).trans (exists_congr fun A => and_congr_right fun _ => ?_))
    constructor
    · intro hold i ia
      obtain_dep ⟨r, rx, s, sx, ir, is', edge⟩ := hold i ia
      exact ⟨r, rx, s, sx, ir, is', ((src.2 r s).mp edge).2.2⟩
    · intro hold i ia
      obtain_dep ⟨r, rx, s, sx, ir, is', edge⟩ := hold i ia
      exact ⟨r, rx, s, sx, ir, is', (src.2 r s).mpr ⟨rx, sx, edge⟩⟩
  · intro x y
    refine (read x y).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨b, ⟨f, fb, val⟩, by'⟩
      exact ⟨f, val, (rep f y).mpr ⟨b, fb, by'⟩⟩
    · rintro ⟨f, val, fy⟩
      obtain_dep ⟨b, fb, by'⟩ := (rep f y).mp fy
      exact ⟨b, ⟨f, fb, val⟩, by'⟩

end YesMetaZFC.SetTheory.InnerModel
