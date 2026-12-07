import YesMetaZFC.SetTheory.Pmax.Condition.PreparationHereditaryMA
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSliceForce
import YesMetaZFC.SetTheory.Pmax.Condition.LevyMAExtension
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence

/-! # 原遗传片段中的 MA 力迫句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 原句直接用准备扩张中 ω 和 ω₁ 的实际检查值。 -/
noncomputable abbrev co_prepared_ma_m : Formula 1 2 := co_ma_le_m (.bound 0) (.bound 1)

theorem co_prepared_ma_closed_l : co_prepared_ma_m.FreeClosed := co_ma_le_m_freeClosed _ _ rfl rfl

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- 两个检查坐标和同一份原遗传片段的名称池。 -/
set_predicate Co_levy_slice_data_d / co_levy_slice_data_m (v:11) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ Formula.satisfies_isRegularCardinal_iff(v[3]) ∧
    v[0] ∈ v[3] ∧ H_d(v[3],v[4]) ∧ v[5] ∈ v[4] ∧ Co_levy_ma_order_d(v[0],v[1],v[2],v[5],v[6]) ∧
    ng_name_sat_l(v[5],v[4],v[8]) ∧ Check_d(v[7],v[0],v[9]) ∧ Check_d(v[7],v[1],v[10]) ∧
    v[9] ∈ v[4] ∧ v[10] ∈ v[4]⟫

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- §7 的实际二步偏序在原 Hχ 中强迫 MA。反射保留同一尾项证书，
    并在同一个实际泛型下把全部原片段名称值识别为扩张的 Hχ。 -/
theorem co_preparation_ma_force_l {η χ H c S : M.Domain} (reg : M.IsRegularCardinal I χ)
    (hH : H_d I χ H) (src : Smem_d I c H S)
    {Q R b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (v : Fin 2 → (smdl_structure_l I (R := S) src.1.2.1).Domain)
    (hw : M.IsOmega (v 0).val) (wχ : M.mem (v 0).val χ)
    (O : Cond_order_d M Q.val R.val Q.val) (data : Co_levy_ma_order_d I (v 0).val (v 1).val η Q.val R.val)
    (bQ : M.mem b.val Q.val) (bz : b.val ≠ Q.val) :
    let L := smdl_structure_l I (R := S) src.1.2.1
    ∃ s : Fin 2 → L.Domain, (∀ i, Check_d L b (v i) (s i)) ∧
      Forces_d L Q R Q co_prepared_ma_m ⟨s,fun _ => Q⟩ b := by
  obtain_dep ⟨s,check⟩ := Classical.axiomOfChoice (fun i =>
    co_slice_check_l CM hw reg.isLimitOrdinal wχ hH src bQ (v i))
  obtain ⟨μ,hμ⟩ := ng_name_exists_l M Z Q.val H
  let ρ : Env M 11 := ⟨fun i => [(v 0).val,(v 1).val,η,χ,H,Q.val,R.val,b.val,μ,(s 0).val,(s 1).val].get i,
    fun _ => μ⟩
  let t : Fin 11 → Term 11 := .bound
  let f : Fin 3 → Term 11 := Fin.cases (.bound 8) (Fin.cases (.bound 9) (fun _ => .bound 10))
  let α := co_levy_slice_data_m t
  let φ := lr_rel_m co_prepared_ma_m (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ co_prepared_ma_closed_l _ _ rfl (fun _ => rfl)
  have fc : ∀ i, (f i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (σ : Env N 11)
      (ord : Cond_order_d N (σ.bound 5) (σ.bound 6) (σ.bound 5)) (premise : Formula.satisfies σ α)
      {U : N.Domain → Prop} (g : Generic_d N (σ.bound 5) (σ.bound 6) (σ.bound 5) U) (bu : U (σ.bound 7))
      (ξ : Env (extension_l N ZN (σ.bound 5) (σ.bound 6) (σ.bound 5) U) 3)
      (hx : ∀ i, Qval_d N (σ.bound 5) (σ.bound 6) (σ.bound 5) U ((f i).eval σ) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let In := kp_pair_l (ZF.modelsKP ZN)
    obtain_dep ⟨hw,rχ,wχ,hH,qH,data,hμ,cw,cκ,sw,sκ⟩ := (co_levy_slice_data_sat_l In CN.1 σ t).mp premise
    let E := extension_l N ZN (σ.bound 5) (σ.bound 6) (σ.bound 5) U
    let Y := ξ.bound 0
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l ord ZN g bu
    have get := ng_value_l ord ZN g hμ (hx 0)
    obtain_dep ⟨rc,layer⟩ := h_generic_l ord CN g hw rχ wχ hH qH bu e ei ef ev get
    obtain_dep ⟨w,k,a,gw,gk,_,wo,_,succ,_,ma⟩ := co_levy_ma_order_extension_l CN data ord g
    have ew : w = e (σ.bound 0) := gw.unique_l ord ZN g ⟨σ.bound 7,σ.bound 9,bu,cw,ev _ _ cw⟩
    have xw : ξ.bound 1 = w := (qval_unique_l (hx 1) (ev _ _ cw)).trans ew.symm
    have xk : ξ.bound 2 = k := Gval_d.unique_l ord ZN g ⟨σ.bound 7,σ.bound 10,bu,cκ,hx 2⟩ gk
    let w₀ : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 1,(get _).mpr ⟨σ.bound 9,sw,hx 1⟩⟩
    let k₀ : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 2,(get _).mpr ⟨σ.bound 10,sκ,hx 2⟩⟩
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨w₀⟩
    let ζ : Env (rt_model_l (M := E) Y ny) 2 := ⟨Fin.cases w₀ (fun _ => k₀),fun _ => w₀⟩
    have ewχ : E.mem w (e (σ.bound 3)) := ew ▸ (image_member_l e ei ef).mpr wχ
    let ZE := ZFC.models_zf_l (preserves_zfc_l ord CN g)
    let IE := kp_pair_l (ZF.modelsKP ZE)
    have lt : ¬ E.CardinalLessOrEqual IE a k := ZF.cardinal_not_le_member_l IE ZE succ.1 succ.2.1
    have sat : Formula.satisfies ζ co_prepared_ma_m :=
      co_hchi_ma_l ZE rc.isLimitOrdinal layer ny w₀ k₀
        (show E.IsOmega (ξ.bound 1) from xw.symm ▸ wo)
        (show E.mem (ξ.bound 1) (e (σ.bound 3)) from xw.symm ▸ ewχ)
        (show ¬ E.CardinalLessOrEqual IE a (ξ.bound 2) from xk.symm ▸ lt)
        (show Ma_d E IE (ξ.bound 1) a from xw.symm ▸ ma)
    exact (sc_relative_sat_l (ng_transitive_l ord ZN g (ZF.h_transitive_l In ZN hH) get) ny
      co_prepared_ma_m co_prepared_ma_closed_l ζ ξ (.bound 0) (fun i => .bound i.succ) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))).mpr sat
  have input : Formula.satisfies ρ α := (co_levy_slice_data_sat_l I Z.1 ρ t).mpr
    ⟨hw,reg,wχ,hH,Q.property,data,hμ,(check 0).2.1,(check 1).2.1,(s 0).property,(s 1).property⟩
  have names : ∀ i, Name_d M Q.val ((f i).eval ρ) := Fin.cases hμ.1
    (Fin.cases (check 0).2.2 (fun _ => (check 1).2.2))
  have force := forces_of_countable_generics_l (Γ := ZFC) φ closed α
    (co_levy_slice_data_m_freeClosed t (fun _ => rfl)) f (.bound 5) (.bound 6) (.bound 5) (.bound 7)
    fc rfl rfl rfl rfl (fun N ZN CN _ σ ord _ _ _ h U g bu ξ hx => valid N CN ZN σ ord h g bu ξ hx)
    Z CM ρ O names bQ bz input
  have q : (fun i => (f i).eval ρ) = Fin.cases μ (fun i => (s i).val) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  rw [q] at force
  exact ⟨s,fun i => (check i).1,co_slice_force_l CM hw reg.isLimitOrdinal wχ hH src O bQ bz hμ co_prepared_ma_m
    co_prepared_ma_closed_l ⟨s,fun _ => Q⟩ (fun i => (check i).2.2) force⟩

end YesMetaZFC.SetTheory.Pmax
