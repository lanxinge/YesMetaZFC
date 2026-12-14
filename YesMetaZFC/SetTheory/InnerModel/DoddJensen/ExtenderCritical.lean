import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderOrdinals

/-! # 扩大代表族后临界点的像不变
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Dj_critical_d (κ δ A : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  hit : M.mem δ A
  lower : M.MemberSubset κ A
  above : M.MemberSubset κ δ
  exactBelow : ∀ i, M.mem i A → M.mem i δ → M.mem i κ

theoremₛ Dj_present_d.critical_l (ok : M.IsOrdinal κ) (p : Dj_present_d k Λ κ X U δ Y V j A) :
    Dj_critical_d κ δ A := by
  obtain ⟨s, _, _, _, fix, ran⟩ := p.base_l Z
  obtain_dep ⟨_, _, _, _, sx, sy, m⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  have od := (m.ordinal_l k sx sy (ja_value_trans_l K lx) s.trans s.move).mp ok
  refine ⟨od, (ran δ).mpr ⟨κ, s.move⟩, (fun i ik => (ran i).mpr ⟨i, fix i ik⟩),
    (fun i ik => (s.mem_iff_l Z (fix i ik) s.move).mp ik), ?_⟩
  intro i ia id'
  obtain_dep ⟨x, xi⟩ := (ran i).mp ia
  have xk := (s.mem_iff_l Z xi s.move).mpr id'
  exact m.inject.1.1.2 x x i (fix x xk) xi ▸ xk

include Z in
theoremₛ Dj_stock_d.identity_l {P : M.Domain → Prop}
    (pool : Dj_stock_d κ A G P) (ka : M.MemberSubset κ A) :
    ∃ H, M.mem H G ∧ ∀ i v, Rd_entry_d i v H → i = v := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have read i x : φ.denote ρ i x ↔ i = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨H, ch, fn, keep⟩ := pool.select pool.index φ ρ (fun i => i.elim0)
    (fun i ik => ⟨i, ik, (read i i).mpr rfl⟩)
  exact ⟨H, (pool.read H).mpr ⟨fn.mono_target_l ka, ch⟩, fun i x ix => ((read x i).mp (keep i x ix)).symm⟩

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable {Q : M.Domain} (pool : Dj_pool_d Λ κ A G)
  (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X)
  (crit : Dj_critical_d κ δ A)
include pool sq full crit

theoremₛ identity_l :
    ∃ H, M.mem H G ∧ (∀ i v, Rd_entry_d i v H → i = v) ∧
      ∀ ξ, M.mem ξ δ → Dj_realize_d F H ξ ξ := by
  obtain_dep ⟨H, hg, id⟩ := (pool.stock_l Z).identity_l Z crit.lower
  exact ⟨H, hg, id, s.coordinates_l Z (pool.stock_l Z) sq (pool.1.product_l Z pool.1.1 pool.1.1 sq)
    full (fun _ _ _ _ _ h => h) hg id s.limit.1 crit.ordinal⟩

/-- 若常值的 κ 截面为 c，而常值本身是 δ 子集，则其坍塌值就是 c 在底层箭头下的像。 -/
theoremₛ constant_subset_l {c d a v} (ca : Rd_entry_d c a j)
    (ck : M.MemberSubset c κ) (dd : M.MemberSubset d δ) (low : ∀ i, M.mem i κ → (M.mem i c ↔ M.mem i d))
    (dv : Dj_cval_d κ δ G F d v) : v = a := by
  obtain_dep ⟨H, hg, id, coords⟩ := s.identity_l Z pool sq full crit
  obtain_dep ⟨f, fg, con, η, yd, fv⟩ := dv
  let y : Dj_term_m G δ := ⟨f, η, fg, yd⟩
  have cf i z (iz : Rd_entry_d i z f) : z = d :=
    (fn0_function_l k (s.functions _ fg)).1.2 i z d iz (con i ((s.functions _ fg).bound_l iz).1)
  have below : M.MemberSubset v δ := by
    intro u uv
    obtain_dep ⟨x, xu⟩ := s.onto_l Z (s.trans_l Z v (s.bound_l Z (x := y) fv) u uv)
    obtain_dep ⟨ξ, xd, hu⟩ := s.ordinal_rep_l Z (pool.stock_l Z) sq
      (pool.1.product_l Z pool.1.1 pool.1.1 sq) full (fun _ _ _ _ _ h => h) hg id xu (y := y) fv uv
      (fun _ w i z iw iz wz => crit.exactBelow w ((s.functions _ x.member).bound_l iw).2
        (dd w (cf i z iz ▸ wz)))
    have hu' := coords ξ xd
    let t : Dj_term_m G δ := ⟨H, ξ, hg, xd⟩
    exact (s.eq_l Z (x := t) (y := t) hu' hu).mpr (s.refl_l Z t) ▸ xd
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.base.graph
  obtain_dep ⟨_, _, lx⟩ := s.base.level
  have tr := ja_value_trans_l K lx
  have ad := (m.subset_l I k src dst tr s.base.trans ca s.move).mp ck
  have fn := m.inject.1
  have cx := fn.input_mem_of_pairMember ca
  have kx := fn.input_mem_of_pairMember s.move
  obtain_dep ⟨P, px, prod⟩ := s.closed.exists_l k .prod cx kx cx
  obtain_dep ⟨R, _, pr⟩ := fn.2.2 P px
  have out := (m.rud_l I k src dst tr s.base.trans .prod ca s.move ca pr).mp prod
  have read {P a b : M.Domain} (p : Rd_fun_d .prod a b a P) (i l : M.Domain) (lb : M.mem l b) :
      Rd_entry_d i l P ↔ M.mem i a := by
    constructor
    · rintro ⟨t, tag, tp⟩
      obtain_dep ⟨_, _, ha, _, pair⟩ := (p t).mp tp
      exact (kpair_injective_l M pair tag).1 ▸ ha
    · intro ia
      obtain_dep ⟨t, pair⟩ := I.total i l
      exact ⟨t, pair, (p t).mpr ⟨i, l, ia, lb, pair⟩⟩
  apply Z.1.eq_of_same_members
  intro ξ
  by_cases xd : M.mem ξ δ
  · refine (s.matrix_l Z (x := ⟨H, ξ, hg, xd⟩) (y := y) (coords ξ xd) fv pr ?_).trans (read out ξ η yd)
    intro i l w z iw lz
    have test := (read prod i l ((s.functions _ fg).bound_l lz).1).trans (low i ((s.functions _ hg).bound_l iw).1)
    rw [← id i w iw, cf l z lz]
    exact test
  · exact iff_of_false (fun hv => xd (below ξ hv)) (fun ha => xd (ad ξ ha))

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
