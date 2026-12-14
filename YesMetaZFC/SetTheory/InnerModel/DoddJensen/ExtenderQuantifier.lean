import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderReindex

/-! # 扩张中的有界量词
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable (choice : Dj_choice_d κ X G)
include choice

/-- 目标见证可带新坐标。先将原赋值和见证投到同一坐标，再利用原坐标上
反例指标集的判定排除假值。反向则在原坐标上直接选择代表。 -/
theoremₛ exists_l (t : Term n) (ct : t.freeSupport = []) {χ}
    (d : χ.IsDelta0) (c : χ.FreeClosed) (child : Dj_los_d δ j G F χ) :
    Dj_los_d δ j G F (Formula.existsMem t χ) := by
  let ψ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) χ
  let p := Formula.existsMem t χ
  have guard : Dj_los_d δ j G F ψ := s.and_l Z
    (s.mem_l Z .newest t.weaken rfl ((Definitional.Term.freeSupport_weaken _).trans ct)) child
  have body (ρ : Env M n) v : Formula.satisfies (ρ.push v) ψ ↔
      M.mem v (t.eval ρ) ∧ Formula.satisfies (ρ.push v) χ := by
    simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken]
  have step ξ (xd : M.mem ξ δ) g (hg : ∀ r, M.mem (g r) G) (ρ : Env M n)
      (rep : ∀ r, Dj_realize_d F (g r) ξ (ρ.bound r)) (r : M.Domain) (rg : M.mem r G)
      (v : M.Domain) (rv : Dj_realize_d F r ξ v) :=
    guard ξ xd (Fin.cases r g) (Fin.cases rg hg) (ρ.push v) (by
      intro a
      induction a using Fin.cases with
      | zero => exact rv
      | succ i => simpa only [Fin.cases_succ, Env.push, fin_cases_succ] using rep i)
  intro ξ xd g hg ρ rep
  have fg r := s.functions _ (hg r)
  by_cases hit : Formula.satisfies ρ p
  · obtain_dep ⟨v, vt, sat⟩ := (Formula.satisfies_existsMem_iff ..).mp hit
    have tt : M.mem (t.eval ρ) T := by
      cases t with
      | free => cases ct
      | bound a => exact s.bound_l Z (x := ⟨g a, ξ, hg a, xd⟩) (rep a)
    obtain_dep ⟨y, yv⟩ := s.onto_l Z (s.trans_l Z _ tt v vt)
    obtain_dep ⟨S, sx, trace⟩ := choice.trace g hg (.existsMem t d) ((Formula.existsMem_freeClosed ..).mpr ⟨ct, c⟩)
    suffices yes : Dj_at_seed_d j ξ (Dj_point_d g p) by
      refine (s.inter_l Z (s.principal_l Z xd) yes).mono_l ?_
      exact fun i h e he => iff_of_true ((dj_point_env_l fg h.1 e he p).mp h.2) hit
    apply (s.dichotomy_l Z xd sx trace).resolve_right
    intro no
    obtain_dep ⟨ζ, a, b, zd, xa, yb⟩ := s.directed_l Z s.omega s.limit xd y.index
    obtain_dep ⟨f, hf, val, read⟩ := s.args_l Z (ρ := ρ) zd xd xa hg rep
    obtain_dep ⟨r, rg, _, rv⟩ := s.reindex_l Z zd y.index yb y.member yv
    obtain_dep ⟨i, ⟨l, il, miss⟩, test⟩ := s.realize_l Z (s.pull_l Z zd xa no) (step ζ zd f hf ρ val r rg v rv)
    have ik := (xa.1.bound_l il).1
    obtain_dep ⟨w, _, iw⟩ := (s.functions _ rg).2.1 i ik
    obtain_dep ⟨e, he⟩ := dj_point_coords_l (fun u => s.functions _ (hf u)) ik
    have sat' := (test (Fin.cases w e) (Fin.cases iw he)).mpr ((body ρ v).mpr ⟨vt, sat⟩)
    let η : Env M n := ⟨e, fun _ => l⟩
    have closed : ψ.FreeClosed := ⟨⟨rfl, (Definitional.Term.freeSupport_weaken _).trans ct⟩, c⟩
    have vw := (body η w).mp ((Formula.closed_env_l _ closed
      (funext (Fin.cases rfl (fun _ => rfl)))).mp sat')
    exact miss ⟨e, fun u => (read i l il u _).mp (he u), (Formula.satisfies_existsMem_iff ..).mpr ⟨w, vw⟩⟩
  · obtain_dep ⟨r, rg, sel⟩ := choice.select g hg t ct d c
    let y : Dj_term_m G δ := ⟨r, ξ, rg, xd⟩
    obtain_dep ⟨v, _, rv⟩ := s.value_l Z y
    refine (s.inter_l Z (s.principal_l Z xd) (step ξ xd g hg ρ rep r rg v rv)).mono_l ?_
    intro i hi e he
    refine iff_of_false (fun ex => ?_) hit
    obtain_dep ⟨u, hu, sat⟩ := sel i hi.1 ⟨e, he, ex⟩
    have vw := (body ρ v).mp ((hi.2 u hu).mp sat)
    exact hit ((Formula.satisfies_existsMem_iff ..).mpr ⟨v, vw⟩)

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
