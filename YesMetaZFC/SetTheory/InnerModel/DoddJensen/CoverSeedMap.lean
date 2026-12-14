import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSeedReserve
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 固定传递底集上的相对层嵌入与基数障碍
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A T : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw

theoremₛ lr_relative_l {a b U L} (g : Lr_map_d k ω B j Φ)
    (read : (⟨3, Relative.ja_value_m .newest (.bound 1) (.bound 2), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (tt : Rd_entry_d T U j) (ab : Rd_entry_d a b j) (lv : Relative.Ja_value_d T a L) :
    ∃ N, Rd_entry_d L N j ∧ Relative.Ja_value_d U b N := by
  let H := rt_model_l B g.ne_l
  let t : H.Domain := ⟨T, g.src_l tt⟩
  let i : H.Domain := ⟨a, g.src_l ab⟩
  obtain_dep ⟨X, lx⟩ := Relative.ja_value_exists_l t g.native i
  have raw := Relative.ja_value_image_l Subtype.val (fun _ _ h => Subtype.ext h)
    (rt_model_full_l g.trans g.ne_l) lx
  have eq : X.val = L := Relative.ja_value_unique_l T K raw lv
  obtain_dep ⟨N, xn⟩ := g.value_l X.property
  let ρ : Env H 3 := ⟨Fin.cases t (Fin.cases i (fun _ => X)), fun _ => t⟩
  let ξ : Env M 3 := ⟨Fin.cases U (Fin.cases b (fun _ => N)), fun _ => U⟩
  have mirror := g.sat_l Z hw read ρ ξ (Fin.cases tt (Fin.cases ab (fun _ => xn)))
  exact ⟨N, eq ▸ xn, (Relative.ja_value_sat_l ξ .newest (.bound 1) (.bound 2)).mp
    (mirror.mp ((Relative.ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr lx))⟩

theoremₛ lr_injection_l {f F a b x y} (g)
    (xy : Rd_entry_d x y j) (ab) (ff : Rd_entry_d f F j) :
    M.IsSetInjectionFromTo I f x a ↔ M.IsSetInjectionFromTo I F y b := by
  let φ := co_inj0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (s t r : M.Domain) : Env M 3 := ⟨Fin.cases s (Fin.cases t (fun _ => r)), fun _ => s⟩
  have read s t r : Formula.satisfies (ρ s t r) φ ↔ M.IsSetInjectionFromTo I r s t :=
    (co_inj0_sat_l Z.1 (ρ s t r) .newest (.bound 1) (.bound 2)).trans (co_inj0_iff_l k)
  exact (read x a f).symm.trans ((g.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (co_inj0_delta_l ..)
    (ρ x a f) (ρ y b F) (Fin.cases xy (Fin.cases ab (fun _ => ff)))).trans (read y b F))

variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include h

/-- 若函数的像属于 K，函数就不能把 η 单射进某个较小序数。 -/
theoremₛ Dj_lift_d.no_inj_l {u} (ut : u.val = τ) (ct : D.IsCardinal J u)
    {a f F} (ae : M.mem a η) (ff) (cf : Dj_core_d k ω F) :
    ¬ M.IsSetInjectionFromTo I f η a := by
  have g := h.toLr_map_d
  obtain_dep ⟨b, ab⟩ := g.value_l (g.trans η (g.src_l h.image) a ae)
  have bt : M.mem b u.val := ut.symm ▸ (g.mem_l Z hw ab h.image).mp ae
  let d : D.Domain := ⟨b, u.property.transitive_l Z bt⟩
  intro inj
  have raw := (lr_injection_l Z hw g h.image ab ff).mp inj
  exact ZF.cardinal_not_le_member_l J W (μ := d) ct bt
    (dj_small_core_l Z hw (a := u) (d := d) ⟨u.property, F, cf, ut.symm ▸ raw⟩)

/-- 在 K 中重作相对层。只要原像底集的像在 K 中，整个层的像都在 K 中。 -/
theoremₛ Dj_lift_d.seed_map_l {U L}
    (read tt) (cu : Dj_core_d k ω U) (lv : Relative.Ja_value_d T η L) :
    ∃ N, Rd_entry_d L N j ∧ Relative.Ja_value_d U τ N ∧ Dj_core_d k ω N := by
  obtain_dep ⟨_, _, _, _, lim, _⟩ := h.slice
  let t : D.Domain := ⟨τ, dj_core_ordinal_l Z τ lim.1⟩
  let a : D.Domain := ⟨U, cu⟩
  obtain_dep ⟨X, lx⟩ := Relative.ja_value_exists_l a (ZF.models_kpi_l W) t
  have im := dj_core_inner_l Z ω
  have raw := Relative.ja_value_image_l Subtype.val im.inj im.full lx
  obtain_dep ⟨N, ln, ly⟩ := lr_relative_l Z hw h.toLr_map_d read tt h.image lv
  have eq : X.val = N := Relative.ja_value_unique_l U K raw ly
  exact ⟨N, ln, ly, eq ▸ X.property⟩

def Dj_no_collapse_d (p : M.Models KP) (η X : M.Domain) : Prop :=
  ∀ a, M.mem a η → ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l p) f η a

theoremₛ Dj_lift_d.no_collapse_l .. (ut ct)
    {L N} (ln : Rd_entry_d L N j) (cn : Dj_core_d k ω N) : Dj_no_collapse_d k η L := by
  have g := h.toLr_map_d
  intro a ae f fl
  obtain_dep ⟨F, ff⟩ := g.value_l (g.trans L (g.src_l ln) f fl)
  exact h.no_inj_l Z hw ut ct ae ff (cn.transitive_l Z ((g.mem_l Z hw ff ln).mp fl))

end YesMetaZFC.SetTheory.InnerModel
