import YesMetaZFC.SetTheory.Stationary.SingleTowerCapture
import YesMetaZFC.SetTheory.Stationary.CountableTowerSeed
import YesMetaZFC.Model.Forcing.Functions.Surjection

/-! # 实际捕获选择图与逐坐标常值加强 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

private set_predicate ct_selected_native_d / ct_selected_m (E z i b) in M satisfies ct_selected_native_sat_l :=
  ⟪b ∈ z ∧ ∃ x4, rd_entry0_sat_l(i, x4, E) ∧ b ∈ x4 ∧ ∃ x5 ∈ b, Ch_hit_d(b, z, x5)⟫

private theorem ct_selected_sat_l (hE : Extensional M) {n} (ρ : Env M n) (E z i b : Term n) : Formula.satisfies ρ (ct_selected_m E z i b) ↔
    M.mem (b.eval ρ) (z.eval ρ) ∧ ∃ e, Rd_entry_d (i.eval ρ) e (E.eval ρ) ∧ M.mem (b.eval ρ) e ∧
      ∃ t, M.mem t (b.eval ρ) ∧ Ch_hit_d (b.eval ρ) (z.eval ρ) t := by
  simp only [ct_selected_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,
    rd_entry0_sat_l hE,Formula.satisfies_existsMem_iff,ch_hit_sat_l,Definitional.Term.eval_weaken]
  rfl

/-- ST11 的选择按整行收集成地面集合图。每个坐标在原泛型的某个加强上变成常值，
    该加强的点在这个常值条件的支撑上具有同一捕获迹。 -/
theorem ct_capture_read_l {ω δ V P R F A a : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ b c, Entry_d M b c R ↔ M.mem b P ∧ M.mem c P ∧ Ft_le_d b c)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (ga : G a)
    (fn : M.IsSetFunctionFromTo I F ω A)
    (predense : ∀ n D, Rd_entry_d n D F → Ct_predense_d I ω V D)
    (legal : ∀ n D b, Rd_entry_d n D F → M.mem b D → M.mem b P) :
    ∃ c U H T, G c ∧ Ft_le_d c a ∧ M.IsUnionOf U c ∧
      M.IsFunctionSpace I T ω U ∧ M.IsSetFunctionFromTo I H c T ∧
      (∀ z h n b D, Rd_entry_d z h H → Rd_entry_d n b h → Rd_entry_d n D F →
        M.mem b D ∧ M.mem b z ∧ ∃ t, M.mem t b ∧ Ch_hit_d b z t) ∧
      ∀ n D, Rd_entry_d n D F → ∃ d b, G d ∧ G b ∧ Ft_le_d d c ∧ Ft_le_d d b ∧ M.mem b D ∧
        ∀ z, M.mem z d → ∃ q h, M.mem q c ∧ Sp_inter_d U z q ∧ Rd_entry_d q h H ∧ Rd_entry_d n b h := by
  obtain ⟨κ,K,c,E,U,hκ,rankK,gc,ca,uc,cover,ef,capture⟩ :=
    ct_generic_capture_l zC hw woodin rank carrier order generic ga fn predense
  obtain ⟨T,space⟩ := ZF.exists_functionSpace Z I ω U
  let ψ : BinarySchema 2 := {
    code := closedₛ .forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
      (ct_selected_m (.bound 4) (.bound 3) (.bound 1) .newest))) }
  let ρ : Env M 2 := ⟨fun _ => E,fun _ => E⟩
  have read z h : ψ.denote ρ z h ↔ ∀ n b, Rd_entry_d n b h → M.mem b z ∧
      ∃ e, Rd_entry_d n e E ∧ M.mem b e ∧ ∃ t, M.mem t b ∧ Ch_hit_d b z t := by
    simp only [ψ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,ct_selected_sat_l Z.1]
    rfl
  obtain ⟨H,hH,rows⟩ := ZFC.uniformize_formula_l I zC ψ ρ (X := c) (Y := T) (by
    intro z hz
    let η : Env M 2 := ⟨Fin.cases z (fun _ => E),fun _ => z⟩
    let φ : BinarySchema 2 := { code := closedₛ ct_selected_m (.bound 3) (.bound 2) (.bound 1) .newest }
    have sel n b : φ.denote η n b ↔ M.mem b z ∧
        ∃ e, Rd_entry_d n e E ∧ M.mem b e ∧ ∃ t, M.mem t b ∧ Ch_hit_d b z t := readₛ ct_selected_sat_l Z.1 ..
    obtain ⟨h,ht,entries⟩ := ZFC.uniformize_formula_l I zC φ η (X := ω) (Y := U) (by
      intro n hn
      obtain ⟨D,_,nD⟩ := fn.2.2 n hn
      obtain ⟨e,_,ne⟩ := ef.2.2 n hn
      obtain ⟨b,be,bz,t,bt,hit⟩ := (capture n D e nD ne).2 z hz
      exact ⟨b,(uc b).mpr ⟨z,hz,bz⟩,(sel n b).mpr ⟨bz,e,ne,be,t,bt,hit⟩⟩)
    exact ⟨h,(space h).mpr ht,(read z h).mpr (fun n b nb => (sel n b).mp (entries n b nb))⟩)
  have unpack z h n b D (zh : Rd_entry_d z h H) (nb : Rd_entry_d n b h) (nD : Rd_entry_d n D F) :
      M.mem b D ∧ M.mem b K ∧ M.mem b z ∧ ∃ t, M.mem t b ∧ Ch_hit_d b z t := by
    obtain ⟨bz,e,ne,be,rest⟩ := (read z h).mp (rows z h zh) n b nb
    have b := ((capture n D e nD ne).1 b).mp be
    exact ⟨b.2,b.1,bz,rest⟩
  refine ⟨c,U,H,T,gc,ca,uc,space,hH,fun z h n b D zh nb nD => ?_,?_⟩
  · obtain ⟨bD,_,bz,rest⟩ := unpack z h n b D zh nb nD
    exact ⟨bD,bz,rest⟩
  intro n D nD
  have hn := fn.input_mem_of_pairMember nD
  let η : Env M 2 := ⟨Fin.cases n (fun _ => H),fun _ => n⟩
  let φ : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ h,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,h,⌜(.bound 3 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 2 : Term 4)⌝ₛ,⌜(.newest : Term 4)⌝ₛ,h)⟫ }
  have sat q b : φ.denote η q b ↔ ∃ h, Rd_entry_d q h H ∧ Rd_entry_d n b h := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,
      Definitional.Term.eval_weaken]
    rfl
  obtain ⟨v,hv,vs⟩ := ZFC.uniformize_formula_l I zC φ η (X := c) (Y := U) (by
    intro q hq
    obtain ⟨h,ht,qh⟩ := hH.2.2 q hq
    obtain ⟨b,bu,nb⟩ := ((space h).mp ht).2.2 n hn
    exact ⟨b,bu,(sat q b).mpr ⟨h,qh,nb⟩⟩)
  have reg q b (qb : Rd_entry_d q b v) : M.mem b q := by
    obtain ⟨h,qh,nb⟩ := (sat q b).mp (vs q b qb)
    exact (unpack q h n b D qh nb nD).2.2.1
  obtain ⟨d,gd,dc,b,_,constant⟩ := ft_generic_normal_l zC hw rank (Ct_carrier_d.refines_l I carrier)
    order generic gc uc hv reg
  have dP := (generic.proper d gd).1
  obtain ⟨_,Y,_,ud,stat⟩ := ((carrier d).mp dP).1
  have reads z (hz : M.mem z d) : ∃ q h, M.mem q c ∧ Sp_inter_d U z q ∧ Rd_entry_d q h H ∧ Rd_entry_d n b h := by
    obtain ⟨q,qc,cap,qb⟩ := constant z hz
    obtain ⟨h,qh,nb⟩ := (sat q b).mp (vs q b qb)
    exact ⟨q,h,qc,cap,qh,nb⟩
  obtain ⟨z,hz⟩ := stat.2.2.1
  obtain ⟨q,h,qc,cap,qh,nb⟩ := reads z hz
  obtain ⟨bD,bK,_,_⟩ := unpack q h n b D qh nb nD
  have bP := legal n D b nD bD
  obtain ⟨_,X,_,ub,_⟩ := ((carrier b).mp bP).1
  have xK := ft_support_rank_l I Z rankK bK ub
  have xu : M.MemberSubset X U := fun x hx => cover x (v_transitive_l I rankK X xK x hx)
  have db : Ft_le_d d b := ⟨Y,X,ud,ub,fun x hx => (ft_le_read_l Z.1 ud uc dc).1 x (xu x hx),fun z hz => by
    obtain ⟨q,h,qc,cap,qh,nb⟩ := reads z hz
    obtain ⟨t,tb,hit⟩ := (unpack q h n b D qh nb nD).2.2.2
    exact ⟨t,tb,fun x => ⟨fun hx => ⟨((cap x).mp (hit.1 x hx)).1,(ub x).mpr (hit.2.1 x hx)⟩,
      fun ⟨xz,xX⟩ => by
        obtain ⟨w,wb,xw⟩ := (ub x).mp xX
        exact hit.2.2 w wb x xw ((cap x).mpr ⟨xz,xu x xX⟩)⟩⟩⟩
  exact ⟨d,b,gd,generic.upward d b gd bP ((order d b).mpr ⟨dP,bP,db⟩),dc,db,bD,reads⟩

end YesMetaZFC.SetTheory.Stationary
