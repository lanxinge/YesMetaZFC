import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeBlock

/-! # 带有序对实参的理论查询
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R j f i x a b r z h D q p u v w η χ m B T : M.Domain}
variable {N ξ ζ σ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 单表输入 w 与一对 z 的存在量词合并为原次数的存在块。
前两槽是 z 和 w，其余槽为原实参。图的求值和指定参数的求值共用此变换。 -/
theoremₛ rg_pair_block_l {l m : Nat} (a b : Fin (l+2)) (arg : Fin m → Fin (l+2))
    {φ : Formula 1 m} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 (l+3), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {c X B R D σ} (hs : Spred_d I c X B R), M.TransitiveSet X → Rd_closed_d X →
      M.MemberSubset σ X → ∀ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) →
        (Rg_block_d hs D σ ψ v ↔ ∃ w, Rg_input_d X D σ w ∧ ∃ z, M.mem z X ∧
          let u : Fin (l+2) → M.Domain := Fin.cases z (Fin.cases w v)
          KPair_d M z (u a) (u b) ∧ Rs_sat_d hs φ (fun i => u (arg i))) := by
  let pos : Fin (l+2) → Fin (l+5) :=
    Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ.succ.succ)
  let tag : Formula 1 (l+5) := .conj (kpair0_m (.bound 0) (.bound (pos a)) (.bound (pos b)))
    (rd_triple0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4))
  have dt : tag.IsDelta0 := .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)
  have ct : tag.FreeClosed := by closedₛ [tag]
  let f := fun i => pos (arg i)
  haveₛ⟨χ,p,h,law⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr.bind_l fun i => .bound (f i)) ((Definitional.Formula.freeClosed_rename f φ).mpr hc)
  refine ⟨.existsE (.existsE χ),.existsE (.existsE p),h,?_⟩
  intro c X B R D σ hs tr cl sx v inside
  haveₛ⟨x,xx⟩ := hs.1.2.1
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N l := ⟨fun i => ⟨v i,inside i⟩,fun _ => ⟨x,xx⟩⟩
  let ξ (i q T : N.Domain) := ((η.push T).push q).push i
  have check (i q T w z : N.Domain) :
      Formula.satisfies (((ξ i q T).push w).push z) χ ↔
        let u : Fin (l+2) → M.Domain := Fin.cases z.val (Fin.cases w.val v)
        (KPair_d M z.val (u a) (u b) ∧ Rd_triple_d w.val i.val q.val T.val) ∧
          Rs_sat_d hs φ (fun r => u (arg r)) := by
    let ζ := ((ξ i q T).push w).push z
    have eq : ∀ r, (ζ.bound (pos r)).val = Fin.cases z.val (Fin.cases w.val v) r :=
      Fin.cases rfl (Fin.cases rfl fun _ => rfl)
    refine (law _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ dt).trans ?_) ?_)
    · refine (Formula.satisfies_conj_iff ..).trans (and_congr ((kpair0_sat_l Z.1 ..).trans ?_)
        (rd_triple0_sat_l Z.1 ..))
      change KPair_d M z.val (ζ.bound (pos a)).val (ζ.bound (pos b)).val ↔ _
      rw [eq,eq]
    change Formula.satisfies ζ (φ.rename f) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l hs hc _).symm.trans (iff_of_eq ?_)
    exact congrArg (Rs_sat_d hs φ) (funext fun r => eq (arg r))
  have ask (i q T : N.Domain) :
      Rs_sat_d hs (.existsE (.existsE χ)) (Fin.cases i.val (Fin.cases q.val (Fin.cases T.val v))) ↔
        ∃ w z : N.Domain, Formula.satisfies (((ξ i q T).push w).push z) χ := by
    have eq : (fun j => ((ξ i q T).bound j).val) = Fin.cases i.val (Fin.cases q.val (Fin.cases T.val v)) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    rw [← eq,rs_sat_iff_l hs (φ := .existsE (.existsE χ)) h]
    simp only [Formula.satisfies_exists_iff]
    rfl
  constructor
  · rintro ⟨T,tx,q,qx,i,ix,ok,low,hit⟩
    haveₛ⟨w,z,yes⟩ := (ask ⟨i,ix⟩ ⟨q,qx⟩ ⟨T,tx⟩).mp ok
    haveₛ⟨⟨pair,key⟩,run⟩ := (check _ _ _ _ _).mp yes
    exact ⟨w.val,⟨i,low,q,qx,T,tx,hit,key⟩,z.val,z.property,pair,run⟩
  rintro ⟨w,input,z,zx,pair,run⟩
  have wx := input.mem_l Z cl sx
  obtain ⟨i,low,q,qx,T,tx,hit,key⟩ := input
  exact ⟨T,tx,q,qx,i,sx _ low,(ask ⟨i,sx _ low⟩ ⟨q,qx⟩ ⟨T,tx⟩).mpr
    ⟨⟨w,wx⟩,⟨z,zx⟩,(check ..).mpr ⟨⟨pair,key⟩,run⟩⟩,low,hit⟩

end YesMetaZFC.SetTheory.InnerModel
