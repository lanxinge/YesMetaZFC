import YesMetaZFC.Model.SetTheory.OmegaLogic.Counterexample
import YesMetaZFC.Model.SetTheory.OmegaLogic.SmallExtension
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # Ω 反例在不可达秩初段中的读取 -/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def ol_cut_body_m : Formula 1 4 :=
  lr_rel_m (ol_counterexample_m (.bound 2) (.bound 1) .newest) (.bound 3) (fun i => .bound (Fin.castSucc i))

theorem ol_cut_body_closed_l : ol_cut_body_m.FreeClosed :=
  lr_rel_closed_l _ (ol_counterexample_m_freeClosed _ _ _ rfl rfl rfl) _ _ rfl (fun _ => rfl)

noncomputable def ol_cut_env_l (X ω T a : M.Domain) : Env M 4 := ⟨fun i => [a,T,ω,X].get i,fun _ => a⟩

private theorem ol_native_ordinal_l (Z : M.Models ZF) {c X R : M.Domain}
    (s : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (a : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) s.1.2.1).Domain) :
    (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) s.1.2.1).IsOrdinal a ↔ M.IsOrdinal a.val := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let n : Nonempty {x // M.mem x X} := ⟨a⟩
  let ρ : Env (rt_model_l X n) 1 := ⟨fun _ => a,fun _ => a⟩
  let η : Env (smdl_structure_l I (R := R) s.1.2.1) 1 := ⟨ρ.bound,ρ.free⟩
  exact (Formula.satisfies_isOrdinal_iff η .newest).symm.trans
    ((smem_formula_l I s n (Formula.isOrdinal .newest) ρ).symm.trans
      ((Formula.satisfies_isOrdinal_iff ρ .newest).trans (rt_ordinal_iff_l tr n (ZF.modelsKP Z) a)))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 小偏序的实际反例可在地面不可达初段中用同一滤子读取。 -/
theorem ol_local_counterexample_l {ω κ X T a α B R z : M.Domain} (hw : M.IsOmega ω)
    (above : M.mem ω κ) (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    (rank : V_d I κ X) (tX : M.mem T X) (aX : M.mem a X) (αX : M.mem α X)
    (bX : M.mem B X) (rX : M.mem R X) (zX : M.mem z X) (oα : M.IsOrdinal α)
    (O : Cond_order_d M B R z) {G} (g : Generic_d M B R z G) {b} (gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain) (ji : Function.Injective j)
    (jf : ∀ x y, (extension_l M Z B R z G).mem y (j x) ↔ ∃ v, M.mem v x ∧ j v = y)
    (jc : ∀ x t, Check_d M b x t → Qval_d M B R z G t (j x))
    (bad :
      let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
      Ol_rank_d J (j ω) (j α) (j T) ∧ ¬ Ol_sentence_d J (j ω) (j α) (j a)) :
    Formula.satisfies (ol_cut_env_l X ω T a) ol_cut_body_m := by
  obtain_dep ⟨c,S,s,zc⟩ := zc_inaccessible_l C hw above reg strong rank
  let N := smdl_structure_l I (R := S) s.1.2.1
  let ZN := ZFC.models_zf_l (zc.native_l I Z hw)
  have tr := v_transitive_l I rank
  have f := smem_full_l I s tr
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  let w : N.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z rank above⟩
  let A : N.Domain := ⟨α,αX⟩
  let Γ : Env N 3 := ⟨Fin.cases ⟨a,aX⟩ (Fin.cases ⟨T,tX⟩ (fun _ => w)),fun _ => w⟩
  let B₀ : N.Domain := ⟨B,bX⟩
  let S₀ : N.Domain := ⟨R,rX⟩
  let z₀ : N.Domain := ⟨z,zX⟩
  have ON : Cond_order_d N B₀ S₀ z₀ := image_cond_order_reflect_l (ZF.modelsKP ZN) Z.1 Subtype.val inj f O
  let gN := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val inj f (B := B₀) (R := S₀) (z := z₀)
  let b₀ : N.Domain := ⟨b,tr B bX b (g.proper b gb).1⟩
  have ord := (ol_native_ordinal_l Z s tr A).mpr oα
  obtain_dep ⟨k,kc,laws⟩ := ol_small_extension_l C s w hw above reg strong rank ZN ON g gb j ji jf jc
  obtain_dep ⟨ht,ha⟩ := laws A ord (Γ.bound 1) (Γ.bound 0)
  have hbad : Ol_bad_generic_d ZN (Γ.bound 2) (Γ.bound 1) (Γ.bound 0) :=
    ⟨B₀,S₀,z₀,ON,G ∘ Subtype.val,gN,b₀,gb,k,kc,A,ord,ht.mpr bad.1,fun h => bad.2 (ha.mp h)⟩
  apply (lr_rel_decode_l I s.1 s.2 tr _ (ol_counterexample_m_freeClosed _ _ _ rfl rfl rfl)
    Γ (ol_cut_env_l X ω T a) (.bound 3) (fun i => .bound (Fin.castSucc i)) rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))).mpr
  exact (ol_counterexample_sat_l ZN.1 Γ (.bound 2) (.bound 1) .newest).mpr (ol_counterexample_of_generic_l ZN hbad)

/-- 在可数背景中由秩段的见证指定正条件，取背景泛型并读取同一个反例。 -/
theorem ol_local_counterexample_up_l (d : Nat → M.Domain) (onto : Function.Surjective d)
    {ω κ X T a : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ) (rank : V_d I κ X)
    (tX : M.mem T X) (aX : M.mem a X) (h : Formula.satisfies (ol_cut_env_l X ω T a) ol_cut_body_m) :
    Ol_bad_generic_d Z ω T a := by
  obtain_dep ⟨c,S,s,zc⟩ := zc_inaccessible_l C hw above reg strong rank
  let N := smdl_structure_l I (R := S) s.1.2.1
  let ZN := ZFC.models_zf_l (zc.native_l I Z hw)
  have tr := v_transitive_l I rank
  have f := smem_full_l I s tr
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  let w : N.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z rank above⟩
  let Γ : Env N 3 := ⟨Fin.cases ⟨a,aX⟩ (Fin.cases ⟨T,tX⟩ (fun _ => w)),fun _ => w⟩
  have sat := (lr_rel_decode_l I s.1 s.2 tr _ (ol_counterexample_m_freeClosed _ _ _ rfl rfl rfl)
    Γ (ol_cut_env_l X ω T a) (.bound 3) (fun i => .bound (Fin.castSucc i)) rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))).mp h
  obtain_dep ⟨B,R,z,p,q,r,α,ON,o,hr,rn,hp,hq,rp,rq,fp,fq⟩ := (ol_counterexample_sat_l ZN.1 Γ (.bound 2) (.bound 1) .newest).mp sat
  let O := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val inj f ON
  obtain_dep ⟨G,g,gr⟩ := internal_generic_l O d onto ((image_member_l Subtype.val inj f).mpr hr) (fun e => rn (inj e))
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l O Z g gr
  let gN := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val inj f
  obtain_dep ⟨k,kc,laws⟩ := ol_small_extension_l C s w hw above reg strong rank ZN ON g gr j ji jf jc
  have ⟨t,n⟩ := ol_counterexample_read_l ZN ON gN (b := r) gr k kc
    (gN.upward r p gr hp rp) (gN.upward r q gr hq rq) fp fq
  obtain_dep ⟨ht,ha⟩ := laws α o (Γ.bound 1) (Γ.bound 0)
  have ord := (ol_native_ordinal_l Z s tr α).mp o
  exact_pack ⟨B.val,R.val,z.val,O,G,g,r.val,gr,j,jc,α.val,ord,ht.mp t,fun h => n (ha.mpr h)⟩

end YesMetaZFC.SetTheory.OmegaLogic
