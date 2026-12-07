import YesMetaZFC.SetTheory.Pmax.Condition.CollapseSeed
import YesMetaZFC.Model.SetTheory.Game.NodeEmbedding

/-! # 同一壳坍塌读回原条件的实际历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在实际回嵌下，原记录的全部有界核验逐项反射。 -/
theorem co_c1_cert0_pull_l {ω K X d c S R f p q : M.Domain} {v : Fin 29 → M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trK : M.TransitiveSet K)
    (src : Smem_d I c X R) (dst : Smem_d I d K S) (map : Smap_d I ω c d X K f)
    (qp : Rd_entry_d q p f) (code : Rt_tuple_d v p) (cert : Co_c1_cert0_d kp v) :
    ∃ w : Fin 29 → M.Domain, Rt_tuple_d w q ∧ (∀ i, Rd_entry_d (w i) (v i) f) ∧ Co_c1_cert0_d kp w := by
  obtain_dep ⟨w,decoded,images⟩ := map.tuple_preimage_l Z hw trX trK src dst qp code
  let ρ : Env M 29 := ⟨w,fun _ => w 0⟩
  let η : Env M 29 := ⟨v,fun _ => v 0⟩
  let e : Fin 29 → Term 29 := fun i => .bound i
  let φ : Formula 1 29 := co_c1_cert0_m e
  have pull := smap_delta_l I Z hw trX trK src dst map φ
    (co_c1_cert0_m_freeClosed e (fun _ => rfl)) (co_c1_cert0_delta_l e) ρ η images
  exact ⟨w,decoded,images,(co_c1_cert0_sat_l kp ρ e).mp (pull.mpr ((co_c1_cert0_sat_l kp η e).mpr cert))⟩

/-- 实际壳回嵌固定根和程序表，保留原条件的全部泛型后继、极限腿及末理想迹。 -/
theorem co_condition_history_collapse_l {ω χ K X d c S R f p q Pow c₀ A R₀ h : M.Domain}
    {v : Fin 29 → M.Domain}
    (hw : M.IsOmega ω) (χlim : M.IsLimitOrdinal χ) (layer : H_d I χ K)
    (trX : M.TransitiveSet X) (wX : M.mem ω X)
    (src : Smem_d I c X R) (dst : Smem_d I d K S) (map : Smap_d I ω c d X K f)
    (qp : Rd_entry_d q p f) (code : Rt_tuple_d v p) (cert : Co_c1_cert0_d kp v)
    (w₀ : v 1 = ω) (cRoot : v 25 = c₀) (root : Smdl_d I c₀ A R₀)
    (kpRoot : (smdl_structure_l I (R := R₀) root.2.1).Models KP)
    (prod : M.IsCartesianProduct I (v 17) ω ω) (ops : M.IsCartesianProduct I (v 2) ω (v 17))
    (codes : Scode_d I ω (v 3))
    (fixed : M.TransitiveSet (v 28)) (inside : ∀ i : Fin 9, M.mem (co_fixed_slots_l v i) (v 28))
    (hK : M.mem h K) (inj : M.IsSetInjectionFromTo I h (v 28) ω)
    (Ωχ : M.mem (v 18) χ) (pow : M.IsPowerSetOf Pow (v 18)) (powK : M.mem Pow K)
    (ns : Ns_ideal_d (v 18) (v 19)) :
    ∃ w : Fin 29 → M.Domain, Rt_tuple_d w q ∧ (∀ i, Rd_entry_d (w i) (v i) f) ∧ Co_c1_cert0_d kp w ∧
      (∀ i : Fin 9, co_fixed_slots_l w i = co_fixed_slots_l v i) ∧
      w 28 = v 28 ∧ (∃ g, M.mem g X ∧ M.IsSetInjectionFromTo I g (w 28) ω) ∧
      It_diagram_d I ω (w 4) (w 5) (w 6) (w 7) ∧
      (∀ i k, M.mem k (w 4) → M.mem i k → Rd_entry_d i k (w 5)) ∧
      Il_input_successors_d Z ω (w 4) (w 6) (w 7) (v 8) (v 9) (v 10) (w 11) ∧ Il_input_limits_d Z (w 4) (w 6) (w 7) ∧
      M.TransitiveSet (w 21) ∧ Smem_d I (w 20) (w 21) (w 22) ∧
      It_map_d (w 7) (v 8) (w 18) (w 23) ∧ Rd_entry_d (v 9) (w 18) (w 23) ∧
      Rd_entry_d (v 10) (w 24) (w 23) ∧ Rd_entry_d (v 26) (w 27) (w 23) ∧
      Smap_d I ω c₀ (w 20) A (w 21) (w 23) ∧
      (∀ B, M.mem B (w 24) ↔ M.mem B (w 21) ∧ M.mem B (w 19)) ∧
      (∃ (aX : M.mem (w 18) X) (nX : M.mem (w 19) X),
        Ns_ideal_d (M := rt_model_l X ⟨⟨w 18,aX⟩⟩) ⟨w 18,aX⟩ ⟨w 19,nX⟩) ∧
      (∀ x, M.mem x (v 28) → Rd_entry_d x x f) := by
  have trK := ZF.h_transitive_l I Z layer
  obtain_dep ⟨w,decoded,images,pulled⟩ := co_c1_cert0_pull_l Z hw trX trK src dst map qp code cert
  obtain_dep ⟨sup,agrees,smallCount⟩ := co_countable_transitive_preimage_l Z hw trX trK src dst map wX (images 28) fixed hK inj
  have pins : ∀ i : Fin 9, co_fixed_slots_l w i = co_fixed_slots_l v i := by
    let k : Fin 9 → Fin 29 := fun i => ([1,17,2,3,8,25,9,10,26] : List (Fin 29)).get i
    intro i
    have rhs (t : Fin 29 → M.Domain) : co_fixed_slots_l t i = t (k i) := by
      apply show ∀ i : Fin 9, co_fixed_slots_l t i = t (k i) from
        Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => Fin.elim0 j))))))))
    rw [rhs w,rhs v]
    exact map.1.2 _ _ _ (images (k i)) (agrees _ (rhs v ▸ inside i))
  have wω : w 1 = ω := (pins 0).trans w₀
  have wP : w 17 = v 17 := pins 1
  have wL : w 2 = v 2 := pins 2
  have wC : w 3 = v 3 := pins 3
  have wz : w 8 = v 8 := pins 4
  have wc : w 25 = c₀ := (pins 5).trans cRoot
  have wk : w 9 = v 9 := pins 6
  have wJ : w 10 = v 10 := pins 7
  have wa : w 26 = v 26 := pins 8
  have hist := pulled.1
  have hw' : M.IsOmega (w 1) := wω.symm ▸ hw
  have prod' : M.IsCartesianProduct I (w 17) (w 1) (w 1) := by simpa only [wP,wω] using prod
  have ops' : M.IsCartesianProduct I (w 2) (w 1) (w 17) := by simpa only [wL,wP,wω] using ops
  have codes' : Scode_d I (w 1) (w 3) := by simpa only [wC,wω] using codes
  obtain_dep ⟨_,zc,lastRow,target,j,ka,jI,ab,_⟩ := pulled.2
  have zc₀ : Rd_entry_d (w 8) c₀ (w 6) := wc ▸ zc
  obtain_dep ⟨diag,linear,steps,limits⟩ := hist.read_l Z hw' zc₀ root kpRoot prod' ops' codes'
  have itrace := co_ns_trace0_iff_l.mp cert.2.2.2.2.2.2.2.2.2
  obtain_dep ⟨localNS,trace⟩ := co_hchi_ns_collapse_l Z hw χlim layer Ωχ pow powK ns trX src dst map
    (images 18) (images 19) (images 21) (images 24) itrace
  change Il_input_successors_d Z (w 1) (w 4) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) at steps
  refine_pack ⟨w,decoded,images,pulled,pins,sup,smallCount,wω ▸ diag,linear,?_,limits,?_⟩
  · exact wJ ▸ wk ▸ wz ▸ wω ▸ steps
  obtain_dep ⟨trY,endModel⟩ := (co_member0_iff_l kp).mp target
  have endMap := diag.elementary (w 8) (w 18) (w 23) c₀ A R₀ (w 20) (w 21) (w 22)
    (it_map0_iff_l.mp j) zc₀ lastRow root endModel.1
  exact_pack ⟨trY,endModel,wz ▸ it_map0_iff_l.mp j,wk ▸ ka,wJ ▸ jI,wa ▸ ab,wω ▸ endMap,trace,
    ⟨map.1.1.input_mem_of_pairMember (images 18),map.1.1.input_mem_of_pairMember (images 19),localNS⟩,agrees⟩

end YesMetaZFC.SetTheory.Pmax
