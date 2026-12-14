import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalElementarity

/-! # 每个临界点的 K 秩段都反射整个 K

对公式作结构归纳。存在量词的见证和全称量词的任一待检对象都可以放在
较晚的秩段中，再利用两层的一致性。这里不要求背景模型外部良基。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


open Ideal
namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

private theoremₛ later_l {i r T P} (p : Dj_iterate_d k d.val Y V i r T P) (R x : D.Domain) :
    ∃ (j B N : M.Domain) (u S : D.Domain), M.mem i j ∧ Dj_iterate_d k d.val Y V j u.val B N ∧
      V_d J u S ∧ D.MemberSubset R S ∧ D.mem x S := by
  have oi : M.IsOrdinal i := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, step, rec, _⟩ := p
    exact ((dj_history0_iff_l k).mp rec).diagram.order.ordinal.mem step.predecessor_mem
  obtainₛ A, pair := ⟪{R, x}⟫ via l
  obtain_dep ⟨j, B, N, H, ij, q, rank, _, ah⟩ := br.capture_l C hw wk card sq bound cut cc i oi A.property
  let u : D.Domain := ⟨j, dj_core_ordinal_l Z j q.stage_l.ordinal⟩
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨S, ls⟩ := ZF.v_exists_l J W ((KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := u)).mpr
    q.stage_l.ordinal)
  have inc := (rk_image_mem_l W Z Subtype.val im.inj im.full ls rank A).mpr ah
  have sub := v_transitive_l J ls A inc
  exact ⟨j, B, N, u, S, ij, q, ls, v_transitive_l J ls R (sub R ((pair R).mpr (.inl rfl))),
    sub x ((pair x).mpr (.inr rfl))⟩

private theoremₛ rank_truth_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    {i T P} {r R} (p : Dj_iterate_d k d.val Y V i r.val T P) (lr : V_d J r R)
    (ρ : Env D n) (par : ∀ i, D.mem (ρ.bound i) R) :
    Formula.satisfies ρ φ ↔ Lr_env_d R ρ.free φ ρ.bound := by
  have row {m} (p : Env D m) (x S : D.Domain) (ψ : Formula 1 (m+1)) :
      Lr_env_d S (p.push x).free ψ (p.push x).bound ↔ Lr_env_d S p.free ψ (Fin.cases x p.bound) := by
    have e : (p.push x).bound = Fin.cases x p.bound := funext (Fin.cases rfl (fun _ => rfl))
    rw [e]
    rfl
  induction φ generalizing i T P r R <;> simp only [Definitional.Formula.FreeClosed] at cl
  case falsum | truth =>
    simp only [Lr_env_d, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff]
  case mem => rw [Formula.satisfies_mem_iff, Lr_env_d]
  case atom => rfl
  case neg φ ih =>
    rw [Formula.satisfies_neg_iff, Lr_env_d]
    balance [not_congr, ih]
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    have left := ih cl.1 p lr ρ par
    have right := jh cl.2 p lr ρ par
    simp only [Lr_env_d, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, left, right]
  case existsE φ ih =>
    rw [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, hx⟩
      obtain_dep ⟨j, B, N, u, S, ij, q, ls, rs, xs⟩ := br.later_l C hw wk card sq bound cut cc p R x
      apply (br.rank_agree_l C hw wk card sq bound cut cc ij p q lr ls (.existsE φ) cl ρ par).mpr
      rw [Lr_env_d]
      exact ⟨x, xs, ((ih cl q ls (ρ.push x) (Fin.cases xs (fun t => rs _ (par t)))).trans (row ρ x S φ)).mp hx⟩
    · rw [Lr_env_d]
      exact fun ⟨x, xr, hx⟩ => ⟨x, ((ih cl p lr (ρ.push x) (Fin.cases xr par)).trans (row ρ x R φ)).mpr hx⟩
  case forallE φ ih =>
    rw [Formula.satisfies_forall_iff]
    constructor
    · rw [Lr_env_d]
      exact fun h x xr => ((ih cl p lr (ρ.push x) (Fin.cases xr par)).trans (row ρ x R φ)).mp (h x)
    · intro h x
      obtain_dep ⟨j, B, N, u, S, ij, q, ls, rs, xs⟩ := br.later_l C hw wk card sq bound cut cc p R x
      have all := (br.rank_agree_l C hw wk card sq bound cut cc ij p q lr ls (.forallE φ) cl ρ par).mp h
      rw [Lr_env_d] at all
      exact ((ih cl q ls (ρ.push x) (Fin.cases xs (fun t => rs _ (par t)))).trans (row ρ x S φ)).mpr (all x xs)

theoremₛ reflect_l {i T P} {r R}
    (p lr) {n} (φ cl) : Lr_reflect_d φ R := by
  intro ρ par
  exact (br.rank_truth_l C hw wk card sq bound cut cc φ cl p lr ρ par).trans
    (lr_rel_open_sat_l φ (ρ.push R) (fun i => .bound i.succ) .newest).symm

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
