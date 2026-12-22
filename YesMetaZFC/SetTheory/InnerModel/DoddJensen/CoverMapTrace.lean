import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreGraphs
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 原像片段上初等图的局部可构造性

把集合里的每一点用 κ 以下的序数编号。编号在搬运后保持不变，因而可以用
两张都在 K 中的编号表定义原映射的限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ E F T j : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_elementary_d.trace_l (elem : Dj_elementary_d k ω E F j)
    (te : M.TransitiveSet E) (tf : M.TransitiveSet F) (ce : Dj_core_d k ω E) (cf : Dj_core_d k ω F)
    (ke : M.mem κ E) (kd : Rd_entry_d κ δ j) (fix : ∀ i, M.mem i κ → Rd_entry_d i i j)
    (xe : M.mem T E) (num : ∃ e, M.mem e E ∧ M.IsSetInjectionFromTo I e T κ) :
    ∃ r, Dj_core_d k ω r ∧ M.IsRestrictionOf I r j T := by
  obtain_dep ⟨c, U, d, V, f, src, dst, res, map⟩ := elem
  obtain_dep ⟨e, ee, inj⟩ := num
  have fn := map.1.1
  chaseₛ [fn] at T as ⟨W, wf, tw⟩
  chaseₛ [fn] at e as ⟨g, gf, eg⟩
  have step := (res.2 κ δ).mpr ⟨ke, kd⟩
  let ψ := co_inj0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let η (x a b : M.Domain) := envₛ[x, a, b]
  have read x a b : Formula.satisfies (η x a b) ψ ↔ M.IsSetInjectionFromTo I b x a :=
    (co_inj0_sat_l Z.1 (η x a b) .newest (.bound 1) (.bound 2)).trans (co_inj0_iff_l k)
  have eq := smap_delta_l I Z hw te tf src dst map ψ (by closedₛ) (co_inj0_delta_l ..)
    (η T κ e) (η W δ g) (by rowₛ)
  have out := (read W δ g).mp (eq.mp ((read T κ e).mpr inj))
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases e (fun _ => g)), fun _ => κ⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (w x z u v) ⟪∃ y ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, u) ∧ ⌜rd_entry0_m⌝ₚ(w, y, v)⟫
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  have sat x y : φ.denote ρ x y ↔ ∃ i, M.mem i κ ∧ Rd_entry_d x i e ∧ Rd_entry_d y i g := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have name x y (xy : Rd_entry_d x y f) i (ik : M.mem i κ) (xi : Rd_entry_d x i e) : Rd_entry_d y i g :=
    (map.entry_l Z hw te tf src dst xy ((res.2 i i).mpr ⟨te κ ke i ik, fix i ik⟩) eg).mp xi
  obtain_dep ⟨r, cr, pairs⟩ := (ce.transitive_l Z xe).relation_l Z hw (cf.transitive_l Z wf) φ ρ
    (by rowₛ [ce.transitive_l Z ke, ce.transitive_l Z ee, cf.transitive_l Z gf])
  refine ⟨r, cr, ?_, fun x y => ⟨?_, ?_⟩⟩
  · intro p pr
    balance via [pairs]
  · rintro ⟨p, tag, pr⟩
    obtain_dep ⟨_, xt, _, _, tag', val⟩ := (pairs p).mp pr
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    obtain_dep ⟨i, ik, xi, yi⟩ := (sat x y).mp val
    chaseₛ [fn, (te T xe x xt)] at x as ⟨z, _, xz⟩
    chaseₛ
  · rintro ⟨xt, xj⟩
    have xy := (res.2 x y).mpr ⟨te T xe x xt, xj⟩
    chaseₛ [inj] at x as ⟨i, ik, xi⟩
    obtain_dep ⟨p, tag⟩ := I.total x y
    exact ⟨p, tag, (pairs p).mpr ⟨x, xt, y, (map.member_l I Z hw src dst xy tw).mp xt,
      tag, (sat x y).mpr ⟨i, ik, xi, name x y xy i ik xi⟩⟩⟩

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

/-- 在后继基数处，片段包含每个成员到前驱基数的实际编号图。 -/
theoremₛ dj_region_number_l {t d A} (wd : M.mem ω d.val) (dt : D.mem d t)
    (lim : M.IsLimitOrdinal t.val) (nt : D.IsHartogsNumber J t d) (ha : H_d J t A)
    (xt : M.mem T A.val) : ∃ e, M.mem e A.val ∧ M.IsSetInjectionFromTo I e T d.val := by
  have im := dj_core_inner_l Z ω
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  letₛ o := ⟪ωₛ[D]⟫ via W
  haveₛ eq := KP.kp_omega_image_eq_l via [l, k, im.inj, im.full]
  have od : D.mem o d := Eq.mpr (congrArg (fun w => M.mem w d.val) eq) wd
  let x : D.Domain := ⟨T, A.property.transitive_l Z xt⟩
  obtain_dep ⟨i, it, _, u⟩ := ZF.hmem_size_l J W ((ha x).mp xt)
  obtain_dep ⟨_, v⟩ := (nt.2 i (nt.1.mem it)).mp it
  obtain_dep ⟨e, inj⟩ := ZF.exists_compositionInjection W J u v
  obtainₛ P, prod := ⟪x ×ₖ d⟫ via l
  have ph := ZF.h_product_limit_l W ho lt (nt.1.transitive d dt o od) ha (A := x) xt
    (ZF.h_ordinal_l J W lt ha dt) prod
  have eh := ZF.h_subsets_l J W lt ha ph e fun p hp => (prod p).mpr ((fn0_of_function_l l inj.1).1 p hp)
  exact ⟨e.val, eh, KP.kp_injection_image_l l k Subtype.val im.inj im.full inj⟩

theoremₛ dj_pull_number_l {B Y} {Φ} (m : Lr_map_d k ω B j Φ)
    (ef : Rd_entry_d E F j) (kd) (ty : Rd_entry_d T Y j)
    (y : ∃ e, M.mem e F ∧ M.IsSetInjectionFromTo I e Y δ) :
    ∃ e, M.mem e E ∧ M.IsSetInjectionFromTo I e T κ := by
  let φ := set! (x X W) ⟪∃ f ∈ x, ⌜co_inj0_m⌝ₚ(X, W, f)⟫
  let ρ (x z a : M.Domain) := envₛ[x, z, a]
  have sat x z a : Formula.satisfies (ρ x z a) φ ↔ ∃ e, M.mem e x ∧ M.IsSetInjectionFromTo I e z a := by
    simp only [φ, Formula.satisfies_existsMem_iff, co_inj0_sat_l Z.1, co_inj0_iff_l k]
    rfl
  have tr := m.delta_l Z hw φ (by closedₛ) (.existsMem _ (co_inj0_delta_l ..))
    (ρ E T κ) (ρ F Y δ) (by rowₛ)
  balance [sat]

end YesMetaZFC.SetTheory.InnerModel
