import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRead
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIterates

/-! # 恒等代表逐点还原目标序数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Q H : M.Domain}

/-- 在 κ 方块上截取外部函数。其余值无需编码。 -/
theoremₛ Dj_stock_d.restrict_l {P : M.Domain → Prop} {f}
    (pool : Dj_stock_d κ A G P) (sq : M.IsCartesianProduct I Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X) (fg : M.mem f G) :
    ∃ R, M.mem R X ∧ ∀ i, M.mem i κ → ∀ a, M.mem a κ → (Rd_entry_d i a R ↔ Rd_entry_d i a f) := by
  let φ : Delta0UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1),delta0 := deltaₛ .mem ..}
  obtain_dep ⟨R,cr,read⟩ := pool.sep cq φ ⟨fun _ => f,fun _ => f⟩ (fun _ => ((pool.read f).mp fg).2)
  have inter z : M.mem z R ↔ M.mem z Q ∧ M.mem z f := read z
  refine ⟨R, full R (fun p hp => ((inter p).mp hp).1) cr, ?_⟩
  intro i ik a ak
  exact ⟨fun ⟨p, tag, pr⟩ => ⟨p, tag, ((inter p).mp pr).2⟩,
    fun ⟨p, tag, pf⟩ => ⟨p, tag, (inter p).mpr ⟨(sq p).mpr ⟨i, ik, a, ak, tag⟩, pf⟩⟩⟩

/-- 支撑 δ 对坐标像中的非空纤维封闭。全支撑的情形自动成立。 -/
def Dj_closed_d (θ j δ : M.Domain) : Prop :=
  ∀ ⦃R S i⦄, Rd_entry_d R S j → M.mem i δ →
    (∃ y, M.mem y θ ∧ Rd_entry_d i y S) → ∃ y, M.mem y δ ∧ Rd_entry_d i y S

namespace Dj_real_d
variable {P : M.Domain → Prop} {θ : M.Domain}
  (s : Dj_real_d k κ X θ δ Y j A G T F)
  (pool : Dj_stock_d κ A G P) (sq : M.IsCartesianProduct I Q κ κ)
  (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
  (close : Dj_closed_d θ j δ)
  (hg : M.mem H G) (id : ∀ i a, Rd_entry_d i a H → i = a)
include s pool sq cq full close hg id

/-- 若逐点隶属迫使左项的取值是低序数，该项可由恒等函数和单一坐标表示。 -/
theoremₛ ordinal_rep_l {x y : Dj_term_m G δ} {u v : M.Domain} (xu : x.value F u) (yv : y.value F v)
    (uv : M.mem u v) (low : ∀ i a l b, Rd_entry_d i a x.fn → Rd_entry_d l b y.fn → M.mem a b → M.mem a κ) :
    ∃ ξ, M.mem ξ δ ∧ Dj_realize_d F H ξ u := by
  obtain_dep ⟨R, rx, restrict⟩ := pool.restrict_l Z sq cq full x.member
  obtain_dep ⟨S, _, rs⟩ := (s.inject).1.2.2 R rx
  obtain_dep ⟨E, E', ee, xy, val⟩ := (s.member_l Z xu yv).mp uv
  let φ : Formula 1 3 := Formula.forallMem .newest (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
      (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 2) .newest (.bound 5)))))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔
      ∀ i, M.mem i a → ∀ l, M.mem l a → Rd_entry_d i l b → ∃ z, M.mem z a ∧ Rd_entry_d i z c := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_existsMem_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have pos := (read κ E R).mpr (by
    intro i ik l lk il
    obtain_dep ⟨a, b, ia, lb, ab⟩ := val i ik l lk il
    have ak := low i a l b ia lb ab
    exact ⟨a, ak, (restrict i ik a ak).mpr ia⟩)
  have abs := s.delta (p := φ) (.forallMem _ (.forallMem _ (.imp
    (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ E R) (ρ θ E' S)
    (Fin.cases s.move (Fin.cases ee (fun _ => rs)))
  obtain_dep ⟨ξ, xd, hit⟩ := close rs x.index
    ((read θ E' S).mp (abs.mp pos) x.pt (s.sub _ x.index) y.pt (s.sub _ y.index) xy)
  let z : Dj_term_m G δ := ⟨H, ξ, hg, xd⟩
  obtain_dep ⟨w, _, zw⟩ := s.value_l Z z
  have same : x.test z κ j Eq := by
    refine ⟨R, S, rs, hit, fun i ik a ak ia => ?_⟩
    obtain_dep ⟨b, _, ab⟩ := (s.functions _ hg).2.1 a ak
    exact ⟨a, b, (restrict i ik a ak).mp ia, ab, id a b ab⟩
  exact ⟨ξ, xd, ((s.eq_l Z xu zw).mpr same).symm ▸ zw⟩

/-- 恒等代表的像传递，坍塌唯一性遂给出每个坐标的实际值。 -/
theoremₛ coordinates_l (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) :
    ∀ ξ, M.mem ξ δ → Dj_realize_d F H ξ ξ := by
  obtainₛ g, fn, spec := ⟪i ∈ δ ↦ x ∈ T | Dj_realize_d(F, H, i, x)⟫ using I
  case total => exact fun i hi => (s.value_l Z ⟨H, i, hg, hi⟩).imp fun _ h => h.2
  case unique =>
    intro i hi x y hx hy
    let t : Dj_term_m G δ := ⟨H, i, hg, hi⟩
    exact (s.eq_l Z (x := t) (y := t) hx hy).mpr (s.refl_l Z t)
  case bound => exact fun i x hi hx => s.bound_l Z (x := ⟨H, i, hg, hi⟩) hx
  obtainₛ R, ran := ⟪ranₛ(g)⟫
  have tr : M.TransitiveSet R := by
    intro v vr u uv
    obtain_dep ⟨i, iv⟩ := (ran v).mp vr
    obtain ⟨hi, hv⟩ := (spec i v).mp iv
    obtain_dep ⟨x, xu⟩ := s.onto_l Z (s.trans_l Z _ (fn.output_mem_of_pairMember iv) _ uv)
    obtain_dep ⟨ξ, xd, val⟩ := s.ordinal_rep_l Z pool sq cq full close hg id xu (y := ⟨H, i, hg, hi⟩) hv uv (by
      intro _ a l b _ lb ab
      have lk := ((s.functions _ hg).bound_l lb).1
      exact ok.transitive b (id l b lb ▸ lk) a ab)
    exact (ran u).mpr ⟨ξ, (spec ξ u).mpr ⟨xd, val⟩⟩
  have col : Mc_map_d δ R g := by
    refine ⟨(fn0_of_function_l k fn).retarget_l (fun i y iy => (ran y).mpr ⟨i, iy⟩),
      fun v => (ran v).mp, ?_⟩
    intro i l u v iu lv
    obtain ⟨hi, hu⟩ := (spec i u).mp iu
    obtain ⟨hl, hv⟩ := (spec l v).mp lv
    exact (s.id_order_l Z hg id hi hl hu hv).symm
  intro ξ xd
  obtain_dep ⟨v, _, xv⟩ := fn.2.2 ξ xd
  have eq := mc_fixed_transitive_l K od.transitive (fun _ h => h) xd (col.canonical_l K tr xv)
  exact ((spec ξ ξ).mp (eq.symm ▸ xv)).2

end Dj_real_d

end YesMetaZFC.SetTheory.InnerModel
