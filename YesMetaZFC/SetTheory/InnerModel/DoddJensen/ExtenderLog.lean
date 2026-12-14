import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderRaise
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffExtension
import YesMetaZFC.Model.SetTheory.TransfiniteChoice
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 记录表示、常值图与坍塌的内部扩张序列
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (l : M.Models KP)

set_predicate Dj_station_d / dj_station_m (ω κ L U δ a) in M using l, l.1 :=
  ⟪∃ D W p A, Rd_quad_d(a,D,W,p,A) ∧ Dj_present_d(ω,κ,L,U,δ,D,W,p,A)⟫

/-- 每一行保存源、靶和给出该步的三张表。 -/
set_predicate Dj_pass_d / dj_pass_m (ω κ L U δ V j r a b) in M using l, l.1, (kp_pair_l l) :=
  ⟪∃ c D W p A T B q E G F m, Rd_triple_d(r,a,b,c) ∧ Rd_quad_d(a,D,W,p,A) ∧
    Rd_quad_d(b,T,B,q,E) ∧ Rd_triple_d(c,G,F,m) ∧
    Dj_present_d(ω,κ,L,U,δ,D,W,p,A) ∧ Dj_present_d(ω,κ,L,U,δ,T,B,q,E) ∧
    Dj_pool_d(ω,κ,A,G) ∧ Dj_ext_raw_d(κ,δ,j,G,T,F) ∧ Dj_principal_d(κ,δ,A,G,T,F,m) ∧
    Ra_cut_d(V,T,B) ∧ ∀ x y z, rd_entry0_sat_l(x,y,p) → rd_entry0_sat_l(y,z,m) → rd_entry0_sat_l(x,z,q)⟫

set_predicate Dj_route_d / dj_route_m (ω κ L U δ V j S r) in M using l, l.1, (kp_pair_l l) :=
  ⟪∃ a b, Dj_pass_d(ω,κ,L,U,δ,V,j,r,a,b) ∧
    ∀ s t u v, Formula.satisfies_isSuccessorLengthSequenceWithLast_iff(S,s) →
      Rd_triple_d(s,t,u,v) → Formula.satisfies_extensionalEq_iff_eq(u,a)⟫

end

theoremₛ Dj_pass_d.end_l {r a b} (pass : Dj_pass_d k ω κ L U δ V j r a b) :
    Dj_station_d k ω κ L U δ b := by
  obtain_dep ⟨_, _, _, _, _, T, B, q, E, _, _, _, _, _, code, _, _, pres, _⟩ := pass
  exact ⟨T, B, q, E, code, pres⟩

theoremₛ Dj_pass_d.code_l .. (pass) :
    ∃ c, Rd_triple_d r a b c := by
  obtain_dep ⟨c, _, _, _, _, _, _, _, _, _, _, _, code, _⟩ := pass
  exact ⟨c, code⟩

structure Dj_log_d (k : M.Models KP) (ω κ L U δ V j H : M.Domain) : Prop where
  single : ∀ {i r s}, Rd_entry_d i r H → Rd_entry_d i s H → r = s
  row : ∀ i, M.mem i ω → ∃ r a b, Rd_entry_d i r H ∧ Dj_pass_d k ω κ L U δ V j r a b
  link : ∀ {i l r s a b c d e f}, M.SuccessorOf l i → Rd_entry_d i r H → Rd_entry_d l s H →
    Rd_triple_d r a b c → Rd_triple_d s d e f → b = d

/-- 沿模型自己的 ω 延拓。只对已构造的初段使用后继存在性。 -/
theoremₛ dj_log_l (C : M.Models ZFC) (hw : M.IsOmega ω)
    (start : ∃ a, Dj_station_d k ω κ L U δ a)
    (advance : ∀ a, Dj_station_d k ω κ L U δ a → ∃ r b, Dj_pass_d k ω κ L U δ V j r a b) :
    ∃ H, Dj_log_d k ω κ L U δ V j H := by
  let φ : BinarySchema 7 := ⟨closedₛ dj_route_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,κ,L,U,δ,V,j].get i, fun _ => ω⟩
  have read S r : φ.denote ρ S r ↔ Dj_route_d k ω κ L U δ V j S r := readₛ dj_route_sat_l k ..
  have data {i S x r} (hist : M.IsRecursiveSequence I (φ.denote ρ) S i) (xr : Rd_entry_d x r S) :
      ∃ R, M.IsRestrictionOf I R S x ∧ Dj_route_d k ω κ L U δ V j R r :=
    (hist.2 x ((hist.1.2.2 x).mpr ⟨r, xr⟩) r xr).imp fun R h => ⟨h.1, (read R r).mp h.2⟩
  obtain_dep ⟨F, run⟩ := ZFC.transfinite_dependent_choice_l I C hw (hw.isOrdinal k) φ ρ (by
    intro i S _ hist
    by_cases last : ∃ s, M.IsSuccessorLengthSequenceWithLast I S s
    · obtain_dep ⟨s, hs⟩ := last
      have ent : ∃ x, Rd_entry_d x s S := by
        obtain_dep ⟨x, _, _, _, _, xs⟩ := hs
        exact ⟨x, xs⟩
      obtain_dep ⟨x, xs⟩ := ent
      obtain_dep ⟨_, _, a, b, prev, _⟩ := data hist xs
      obtain_dep ⟨r, d, next⟩ := advance b (prev.end_l Z)
      refine ⟨r, (read S r).mpr ⟨b, d, next, ?_⟩⟩
      intro t p q u ht code
      obtain_dep ⟨_, src⟩ := prev.code_l Z
      exact ((Rd_triple_d.unique_l (hs.last_eq Z.1 ht ▸ src) code).2.1).symm
    obtain_dep ⟨a, src⟩ := start
    obtain_dep ⟨r, b, p⟩ := advance a src
    exact ⟨r, (read S r).mpr ⟨a, b, p, fun t _ _ _ ht => (last ⟨t, ht⟩).elim⟩⟩)
  refine ⟨F, fun {i r s} ir is' => run.1.2.1.2 i r s ir is', ?_, ?_⟩
  · intro i iw
    obtain_dep ⟨r, ir⟩ := (run.1.2.2 i).mp iw
    obtain_dep ⟨_, _, a, b, p, _⟩ := data run ir
    exact ⟨r, a, b, ir, p⟩
  intro i l r s a b c d e f il ir ls hr hs
  obtain_dep ⟨R, res, x, y, p, eq⟩ := data run ls
  obtain_dep ⟨_, code⟩ := p.code_l Z
  have last : M.IsSuccessorLengthSequenceWithLast I R r :=
    ⟨i, (hw.isOrdinal k).mem ((run.1.2.2 i).mpr ⟨r, ir⟩), l, il,
      run.1.restriction ((run.1.2.2 l).mpr ⟨s, ls⟩) res, (res.2 i r).mpr ⟨il.predecessor_mem, ir⟩⟩
  exact (eq r a b c last hr).trans (code.unique_l hs).1

end YesMetaZFC.SetTheory.InnerModel
