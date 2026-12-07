import YesMetaZFC.SetTheory.Pmax.Closure.NativeScheduledRun

/-! # 实际条件在自身第一不可数序数处的末端 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 末端取同一条件内的实际坐标。背景的初等性和行理论直接读取这些坐标的像。 -/
structure Cl_native_terminal_d {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    (ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V : W[P.src,P.R].Domain) : Prop where
  native : Cl_stage_run_native_d P.kpD ω₀ P.k z₀ E P.k T Qs Gs H As L U
  preserve : ∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain)
    (w : Fin 6 → W[P.src,P.R].Domain), Cl_tape_slots_d r s v u w →
    Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U
  range : W[P.src,P.R].IsRangeOf (kp_pair_l P.kpD) B H
  club : Oc_club_d P.k B
  stages : Cl_stage_run_d CM ω₀.val Ω z₀.val P.k.val T.val Qs.val Gs.val H.val As.val L.val E.val
  native_cones : Cl_limit_cones_d P.kpD ω₀ P.k Qs Gs C
  cones : Cl_limit_cones_d K ω₀.val P.k.val Qs.val Gs.val C.val
  legs : Cl_limit_legs_d K P.k.val C.val D.val
  core : Cl_row_core_d CM ω₀.val Ω z₀.val P.k.val b.val E.val A.val N.val J.val V.val
  parameter_union : ∀ x, W[P.src,P.R].mem x b ↔
    ∃ t a, Rd_entry_d t a As ∧ W[P.src,P.R].mem x a
  incoming : Cl_native_incoming_d P.kpD ω₀ P.k Qs Gs H As P.k b N C D
  move : Cl_native_limit_move_d P.kpD ω₀ z₀ E Qs H As J V D
  archive_prefix : ∀ t, M.mem t P.k.val → ∀ δ a F N J X, Cl_limit_row_table_d CM ω₀.val Ω z₀.val δ a E.val F N J X →
    Rd_entry_d t δ H.val → Rd_entry_d t a As.val →
    (∀ i Q, Rd_entry_d i Q Qs.val → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d t c Q ∧ Smem_d I c Y R) →
    Cl_archive_prefix_d ω₀.val z₀.val δ a P.k.val b.val E.val

/-- 从同一条实际递归的指定值读取旧高度和参数，其普通档案的严格前段进入末档案。 -/
theorem Cl_native_terminal_d.tape_archive_prefix_l {ω Ω z q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z q}
    {ω₀ z₀ E S F T Qs Gs H As L U C D B b A N J V i r s : W[P.src,P.R].Domain}
    {v : Fin 7 → W[P.src,P.R].Domain} {u : Fin 4 → W[P.src,P.R].Domain} {w : Fin 6 → W[P.src,P.R].Domain}
    (h : Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F P.k)
    (ir : Rd_entry_d i r F) (slots : Cl_tape_slots_d r s v u w) :
    Cl_archive_prefix_d ω₀.val z₀.val (w 0).val (w 1).val P.k.val b.val E.val := by
  let W := W[P.src,P.R]
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have rd := image_entry_iff_l e ei full (KP.exists_pair P.kpD) K.1
  have ik := (image_member_l e ei full).mpr ((tape.1.2.2 i).mpr ⟨r,ir⟩)
  obtain_dep ⟨_,iκ,ia,_,_,_⟩ := cl_tape_stage_native_l P.kpD h.native tape ir slots (h.preserve i r s ir v u w slots).1
  obtain_dep ⟨δ,a,F₀,N₀,J₀,X,old,id,ab,charts⟩ := h.stages.stage (e i) ik
  have ed : δ = (w 0).val := h.stages.heights.1.2 (e i) δ (e (w 0)) id ((rd ..).mp iκ)
  have ea : a = (w 1).val := h.stages.parameters.1.2 (e i) a (e (w 1)) ab ((rd ..).mp ia)
  rw [← ed,← ea]
  exact h.archive_prefix (e i) ik δ a F₀ N₀ J₀ X old id ab charts

/-- 对全长递归使用 κ 的实际编号，沿同一个共同图收回标准末端行表和普通历史。 -/
theorem Co_pmax_condition_d.tape_terminal_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F P.k) :
    ∃ T Qs Gs H As L U C D B b A N J V, Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V := by
  let W := W[P.src,P.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := P.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l k) P.k ω₀ := eq.symm ▸ P.height
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have lim := co_hartogs_omega_limit_l k wo ht
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  have scale := cl_limit_scale_l Z k sep e ei full wo nw ht lim.1 (.inr ⟨rfl,rfl⟩)
  obtain_dep ⟨T,Qs,Gs,H,As,L,U,C,D,β,b,A,N,J,V,run,keep,h,ctab,cones,legs,core,_,_,sup,params,incoming,move,arch,_⟩ :=
    P.tape_limit_rows_l CM wω zz wf hw zero hΩ chain roots lim scale tape
  obtain_dep ⟨limit,B,range,club⟩ := cl_native_run_critical_l k wo ht tape run
    (fun i r s ir v u w slots => (keep i r s ir v u w slots).1)
  have height : β = P.k := k.1.eq_of_same_members _ _ fun x => (sup x).trans (limit x).symm
  subst β
  exact_pack ⟨T,Qs,Gs,H,As,L,U,C,D,B,b,A,N,J,V,⟨run,keep,range,club,h,ctab,cones,legs,core,params,incoming,move,arch⟩⟩

end YesMetaZFC.SetTheory.Pmax
