import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedAdvance

/-! # 全长实际迭代同时保留平稳调度和配对滤子决定 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF) in
/-- 原前缀的四张表逐项相容。每一后继增加一条真实配对记录。 -/
set_predicate Cl_pair_next_d / cl_pair_next_m (ω Ω z c κ J S A B g F r) in M using Z, Z.1, (ZF.modelsKP Z),
    (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Co_next_d(ω,Ω,z,c,κ,J,S,F,r) ∧ ∀ i, esp_domain(i,F) → ∀ v : 6, rt_tuple_sat_l(v,r) →
    ∀ ξ, KP.succ0_sat_l(i,ξ) → ∃ U, rd_entry0_sat_l(i,U,v[4] ) ∧ cl_pair_bit_sat_l(z,A,B,g,ξ,v[3] ,v[4] ,U)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 实际替换及超限依赖选择收全配对历史。末表同时保留每一原 Ulam 请求和旧位决定。 -/
theorem cl_paired_history_l
    {ω Ω z c X R κ J P A B B₁ U D E₀ g : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P)
    (size : M.CardinalLessOrEqual I X ω) (iter : Co_iterable_d Z ω Ω z c κ J)
    (aX : M.mem A X) (bX : M.mem B X) (b₁X : M.mem B₁ X)
    (bp : Id_pos_d κ J B) (b₁p : Id_pos_d κ J B₁) (bdis : ∀ x, M.mem x B → ¬ M.mem x B₁)
    (gf : M.IsSetFunctionFromTo I g E₀ D) (earlier : ∀ i j, Rd_entry_d j i g → M.mem i j)
    (apart : ∀ i, M.mem i E₀ → ¬ M.mem i D)
    (kept : ∀ t W, Rd_entry_d t W U → M.MemberSubset W D)
    (dis : ∀ p q C D, Rd_entry_d p C U → Rd_entry_d q D U → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D)
    {S : M.Domain} (points : ∀ a, M.mem a E₀ → Cl_root_point_d CM ω z c κ J S a) :
    ∃ η F T Q G H E, M.SuccessorOf η Ω ∧
      M.IsRecursiveSequence I (Cl_pair_next_d Z ω Ω z c κ J U A B g) F η ∧
      Co_history_d Z ω Ω z c κ J U η T Q G H E ∧
      (∃ r, Rd_entry_d Ω r F ∧ Rt_tuple_d (fun i : Fin 6 => [η,T,Q,G,H,E].get i) r) ∧
      ∀ i ξ, M.mem i Ω → M.SuccessorOf i ξ →
        ∃ V, Rd_entry_d i V H ∧ Cl_pair_bit_d z A B g ξ G H V := by
  have lim := co_hartogs_omega_limit_l K hw hΩ
  let ρ : Env M 10 := ⟨fun i => [ω,Ω,z,c,κ,J,U,A,B,g].get i,fun _ => z⟩
  let φ : BinarySchema 10 := {
    code := closedₛ cl_pair_next_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest }
  let extra (i G H : M.Domain) := ∀ ξ, M.SuccessorOf i ξ → ∃ V, Rd_entry_d i V H ∧ Cl_pair_bit_d z A B g ξ G H V
  have spec F r : φ.denote ρ F r ↔ Cl_pair_next_d Z ω Ω z c κ J U A B g F r :=
    readₛ cl_pair_next_sat_l Z ((ρ.push F).push r) ..
  obtain ⟨η,F,T,Q,G,H,E,hη,run,hist,r,Ωr,cr⟩ := co_scheduled_history_schema_l CM hw lim zero root size φ ρ extra
    spec (fun _ _ ξ h => (zero ξ h.predecessor_mem).elim) (fun _ _ _ _ _ _ iΩ hist =>
      cl_paired_advance_l CM hw (ZFC.dc_l I CM hw) lim hΩ iΩ zero iter root aX bX b₁X bp b₁p bdis
        gf earlier apart kept dis points hist)
  have plain : M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J U) F η := by
    refine ⟨run.1,fun i hi r ir => ?_⟩
    obtain ⟨W,cut,h⟩ := run.2 i hi r ir
    exact ⟨W,cut,((spec W r).mp h).1⟩
  have full := co_next_read_l Z plain Ωr
  obtain ⟨W,wF,v,cv,_,_,keep⟩ := full
  have eqv := rt_tuple_inj_l cv cr
  have op_eq : φ.denote ρ = Cl_pair_next_d Z ω Ω z c κ J U A B g := funext fun F => funext fun r => propext (spec F r)
  refine ⟨η,F,T,Q,G,H,E,hη,op_eq ▸ run,hist,⟨r,Ωr,cr⟩,?_⟩
  intro i ξ iΩ si
  have iη := (hη i).mpr (Or.inl iΩ)
  obtain ⟨t,it⟩ := (run.1.2.2 i).mp iη
  obtain ⟨A,cut,q⟩ := run.2 i iη t it
  obtain ⟨_,_,u,cu,su,old,_⟩ := co_next_read_l Z plain it
  have more := ((spec A t).mp q).2 i (run.1.restriction iη cut).2.2 u cu ξ si
  obtain ⟨V,iV,decide⟩ := more
  have preserve : Co_keeps_d (u 0) (u 2) (u 3) (u 4) (u 5) Q G H E := by
    have h := keep i t ((wF.2 i t).mpr ⟨iΩ,it⟩) u cu
    rw [eqv] at h
    exact h
  have oi := old.1.order.ordinal
  have ξu := oi.transitive i su.predecessor_mem ξ si.predecessor_mem
  refine ⟨V,(preserve.2.2.1 i su.predecessor_mem V).mpr iV,?_⟩
  intro a ia
  obtain ⟨b,p,q,W,x,y,ba,zp,zq,px,qy,bW,bit⟩ := decide a ia
  have aξ := earlier a ξ ia
  have au := oi.transitive ξ ξu a aξ
  have ob := KP.successor_isOrdinal K (oi.mem au) ba
  have bu := ordinal_down_l K ob oi (b := ξ) (fun w hw => ((ba w).mp hw).elim
    ((oi.mem ξu).transitive a aξ w) (fun e => (Z.1.eq_of_same_members w a e).symm ▸ aξ)) ξu
  exact ⟨b,p,q,W,x,y,ba,(preserve.2.1 z a p au).mpr zp,(preserve.2.1 z ξ q ξu).mpr zq,
    px,qy,(preserve.2.2.1 b bu W).mpr bW,bit⟩

end YesMetaZFC.SetTheory.Pmax
