import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSliceForce
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence
import YesMetaZFC.SetTheory.Pmax.Hull.CofinalClosure
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCheckedCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 正则小壳迫后的临界长函数与可数传递覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Co_prepared_representatives_d / co_prepared_representatives_m (κ C) in M using (Extensional M) :=
  ⟪∀ f, fn0_sat_l(κ,C,f) → f ∈ C⟫

noncomputable abbrev co_prepared_rep_m : Formula 1 2 :=
  .conj (co_prepared_representatives_m (.bound 0) (.bound 1))
    (.existsE (.conj (Formula.isOmega .newest) (kh_cover_closed_m .newest (.bound 2))))

theorem co_prepared_rep_closed_l : co_prepared_rep_m.FreeClosed :=
  ⟨co_prepared_representatives_m_freeClosed _ _ rfl rfl,
    Formula.isOmega_freeClosed _ rfl,kh_cover_closed_syntax_l _ _ rfl rfl⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
private set_predicate Co_rep_force_data_d / co_rep_force_data_m (v:12) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ v[0] ∈ v[2] ∧ v[1] ∈ v[2] ∧
    Formula.satisfies_isRegularCardinal_iff(v[2]) ∧ Formula.satisfies_isTransitive_iff(v[3]) ∧
    H_d(v[2] ,v[4]) ∧ v[5] ∈ v[4] ∧ ng_name_sat_l(v[5] ,v[3] ,v[9]) ∧
    Check_d(v[8] ,v[1] ,v[10]) ∧ ng_name_sat_l(v[5] ,v[4] ,v[11]) ∧ v[10] ∈ v[3] ∧ v[11] ∈ v[3]⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原大壳中同时力迫正则截面的代表函数与可数传递覆盖闭性。
    两种证书均在规范名称的同一真实值域中取得，有界检验沿传递包含绝对。 -/
theorem co_prepared_rep_force_l {ω κ χ θ H c S C : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H) (src : Smem_d I c H S)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (kχ : M.mem κ χ) (hC : H_d I χ C)
    {Q R z b s t : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M Q.val R.val z.val) (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val)
    (qC : M.mem Q.val C) (cs : Check_d M b.val κ s.val) (ct : Ng_name_d M Q.val C t.val) :
    Forces_d _ Q R z co_prepared_rep_m ⟨Fin.cases s (fun _ => t),fun _ => Q⟩ b := by
  obtain_dep ⟨a,ha⟩ := ng_name_exists_l M Z Q.val H
  let ρ : Env M 12 := ⟨fun i => [ω,κ,χ,H,C,Q.val,R.val,z.val,b.val,a,s.val,t.val].get i,fun _ => a⟩
  let u : Fin 12 → Term 12 := .bound
  let f : Fin 3 → Term 12 := Fin.cases (.bound 9) (Fin.cases (.bound 10) (fun _ => .bound 11))
  let α := co_rep_force_data_m u
  let φ := lr_rel_m co_prepared_rep_m (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ co_prepared_rep_closed_l _ _ rfl (fun _ => rfl)
  have ns := check_name_l M (check_range_l M Z) bQ cs
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (η : Env N 12)
      (O : Cond_order_d N (η.bound 5) (η.bound 6) (η.bound 7)) (premise : Formula.satisfies η α)
      {G : N.Domain → Prop} (g : Generic_d N (η.bound 5) (η.bound 6) (η.bound 7) G) (bg : G (η.bound 8))
      (ξ : Env (extension_l N ZN (η.bound 5) (η.bound 6) (η.bound 7) G) 3)
      (hx : ∀ i, Qval_d N (η.bound 5) (η.bound 6) (η.bound 7) G ((f i).eval η) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let I' := kp_pair_l (ZF.modelsKP ZN)
    let E := extension_l N ZN (η.bound 5) (η.bound 6) (η.bound 7) G
    let ZE := preserves_zf_l O ZN g
    let J := kp_pair_l (ZF.modelsKP ZE)
    obtain_dep ⟨hw,wχ,kχ,reg,tr,hC,qC,ha,cs,ct,sH,tH⟩ := (co_rep_force_data_sat_l I' CN.1 η u).mp premise
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l O ZN g bg
    have get := ng_value_l O ZN g ha (hx 0)
    obtain_dep ⟨reg',layer⟩ := h_generic_l O CN g hw reg wχ hC qC bg e ei ef ev
      (ng_value_l O ZN g ct (hx 2))
    have wE := image_omega_l (hEN := ZE.1) e ei ef ZN (internal_foundation_l O ZN g) hw
      (fun A => KP.difference_exists_d (ZF.modelsKP ZE) A (e (η.bound 0)))
    have xk : ξ.bound 1 = e (η.bound 1) := qval_unique_l (hx 1) (ev _ _ cs)
    have kE : E.mem (ξ.bound 1) (e (η.bound 2)) := xk.symm ▸ (image_member_l e ei ef).mpr kχ
    let Y := ξ.bound 0
    let k : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 1,(get _).mpr ⟨η.bound 10,sH,hx 1⟩⟩
    let C : {x : E.Domain // E.mem x Y} := ⟨ξ.bound 2,(get _).mpr ⟨η.bound 11,tH,hx 2⟩⟩
    let ny : Nonempty {x : E.Domain // E.mem x Y} := ⟨k⟩
    let L := rt_model_l Y ny
    let ζ : Env L 2 := ⟨Fin.cases k (fun _ => C),fun _ => k⟩
    have trY := ng_transitive_l O ZN g tr get
    have kC := ZF.h_ordinal_l J ZE reg'.isLimitOrdinal layer kE
    obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection ZE J (ξ.bound 1)
    have rep : Formula.satisfies ζ (co_prepared_representatives_m (.bound 0) (.bound 1)) :=
      (co_prepared_representatives_sat_l (rt_model_ext_l ZE.1 trY ny) ζ (.bound 0) (.bound 1)).mpr fun F fn => by
        let env : Env L 3 := ζ.push F
        have old := (fn0_sat_l (rt_model_ext_l ZE.1 trY ny) env (.bound 1) (.bound 2) .newest).mpr fn
        have full := (rt_model_delta_l trY ny (fn0_delta_l (.bound 1 : Term 3) (.bound 2) .newest) env).mp old
        have actual : Fn0_d (ξ.bound 1) (ξ.bound 2) F.val :=
          (fn0_sat_l ZE.1 (image_env_l (M := L) (N := E) Subtype.val env) (.bound 1) (.bound 2) .newest).mp full
        exact mh_cofinal_function_l (preserves_zfc_l O CN g) wE reg' ((image_member_l e ei ef).mpr wχ)
          kE kE layer kC ⟨id,ii.1⟩ (fn0_function_l (ZF.modelsKP ZE) actual)
    have wχ' := (image_member_l e ei ef).mpr wχ
    have wC := ZF.h_ordinal_l J ZE reg'.isLimitOrdinal layer wχ'
    let w : L.Domain := ⟨e (η.bound 0),trY C.val C.property _ wC⟩
    have covers : Formula.satisfies (ζ.push w) (kh_cover_closed_m .newest (.bound 2)) :=
      (kh_cover_closed_relative_l ZE.1 trY ny (ζ.push w) .newest (.bound 2)).mpr
        fun _ _ _ _ _ _ actual => kh_cover_members_l ZE wE reg'.isLimitOrdinal wχ' layer actual
    have sat : Formula.satisfies ζ co_prepared_rep_m :=
      (Formula.satisfies_conj_iff ..).mpr ⟨rep,(Formula.satisfies_exists_iff ..).mpr ⟨w,
        (Formula.satisfies_conj_iff ..).mpr ⟨
          (Formula.satisfies_isOmega_iff (ζ.push w) .newest).mpr (rt_omega_l trY ny ZE.1 w wE),covers⟩⟩⟩
    exact (sc_relative_sat_l trY ny co_prepared_rep_m co_prepared_rep_closed_l ζ ξ (.bound 0)
      (fun i => .bound i.succ) rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))).mpr sat
  have input : Formula.satisfies ρ α := (co_rep_force_data_sat_l I Z.1 ρ u).mpr
    ⟨hw,wχ,kχ,reg,ZF.h_transitive_l I Z hH,hC,qC,ha,cs,ct,s.property,t.property⟩
  have force := forces_of_countable_generics_l (Γ := ZFC) φ closed α (co_rep_force_data_m_freeClosed u (fun _ => rfl))
    f (.bound 5) (.bound 6) (.bound 7) (.bound 8) (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) rfl rfl rfl rfl
    (fun N ZN CN _ η O _ _ _ yes G g bg ξ hx => valid N CN ZN η O yes g bg ξ hx)
    Z CM ρ O (Fin.cases ha.1 (Fin.cases ns (fun _ => ct.1))) bQ bz input
  let η : Env _ 2 := ⟨Fin.cases s (fun _ => t),fun _ => Q⟩
  let ψ : Env M 3 := ⟨Fin.cases a (fun i => (η.bound i).val),fun _ => a⟩
  have args : ∀ i, (f i).eval ρ = ψ.bound i := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))
  have native := (forces_env_l Z.1 φ closed _ ψ args b.val).mp force
  exact co_slice_force_l CM hw lim wθ hH src O bQ bz ha co_prepared_rep_m co_prepared_rep_closed_l η
    (Fin.cases ns (fun _ => ct.1)) native

/-- 规范名称所用的成员检验沿原大壳的实际包含绝对。 -/
theorem co_slice_ng_image_l {ω θ H c S : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H) (src : Smem_d I c H S)
    {Q C t : (smdl_structure_l I (R := S) src.1.2.1).Domain} (ct : Ng_name_d _ Q C t) :
    Ng_name_d M Q.val C.val t.val := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  have tr := ZF.h_transitive_l I Z hH
  have named := smem_name_l CM hw lim wθ hH src.1 src.2 Q
  refine ⟨(named t).mp ct.1,fun s p => ⟨?_,?_⟩⟩
  · intro edge
    obtain_dep ⟨sH,pH⟩ := trans_entry_l tr t.property edge
    let a : L.Domain := ⟨s,sH⟩
    let b : L.Domain := ⟨p,pH⟩
    obtain_dep ⟨sC,ns,pQ⟩ := (ct.2 a b).mp ((smem_entry_l I src.1 src.2 tr a b t).mpr edge)
    exact ⟨(smem_member_l I src.1 src.2 a C).mp sC,(named a).mp ns,(smem_member_l I src.1 src.2 b Q).mp pQ⟩
  · rintro ⟨sC,ns,pQ⟩
    let a : L.Domain := ⟨s,tr C.val C.property s sC⟩
    let b : L.Domain := ⟨p,tr Q.val Q.property p pQ⟩
    exact (smem_entry_l I src.1 src.2 tr a b t).mp ((ct.2 a b).mpr
      ⟨(smem_member_l I src.1 src.2 a C).mpr sC,(named a).mpr ns,(smem_member_l I src.1 src.2 b Q).mpr pQ⟩)

/-- 把规范小壳名称和临界检查名沿同一条回嵌运送，在实际泛型下读取两种截面闭性。 -/
theorem co_prepared_rep_collapse_l {ω κ χ θ H C N c d S T f Q' R' z' : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (kχ : M.mem κ χ) (hC : H_d I χ C)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H f)
    {Q R z b t a k : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    (qf : Rd_entry_d Q.val Q' f) (rf : Rd_entry_d R.val R' f) (zf : Rd_entry_d z.val z' f)
    (af : Rd_entry_d a.val C f) (kf : Rd_entry_d k.val κ f)
    (O' : Cond_order_d M Q' R' z') (qC : M.mem Q' C)
    (canon : Ng_name_d _ Q a t)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b) :
    let L := smdl_structure_l I (R := T) src.1.2.1
    let E := ext_structure_l (il_weak_names_l kp wf Q) G
    ∀ (w D : E.Domain), w.val = ground_map_l L wf k → Val_d L Q G t D.val →
      Formula.satisfies (⟨Fin.cases w (fun _ => D),fun _ => w⟩ : Env E 2) co_prepared_rep_m := by
  intro L E w D wv tD
  let V := smdl_structure_l I (R := S) dst.1.2.1
  have kv := mh_h_kp_l CM hw lim wθ hH dst
  obtain_dep ⟨j,elem,graph⟩ := map.project_l I Z hw src.1 dst.1
  have eq {x : L.Domain} {u} (h : Rd_entry_d x.val u f) : (j x).val = u :=
    map.1.1.1.2 _ _ _ (graph x) h
  have hq := eq qf
  have hr := eq rf
  have hz := eq zf
  have ha := eq af
  have hk := eq kf
  have bQ := (g.proper b bg).1
  have bj : V.mem (j b) (j Q) := by
    let env : Env L 2 := ⟨fun i => [b,Q].get i,fun _ => b⟩
    let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
    have h : Formula.satisfies env φ := (Formula.satisfies_mem_iff env (.bound 0) (.bound 1)).mpr bQ
    exact (Formula.satisfies_mem_iff (image_env_l j env) (.bound 0) (.bound 1)).mp
      ((elem φ (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]) env).mp h)
  have b'Q := (smem_member_l I dst.1 dst.2 (j b) (j Q)).mp bj
  have bn : (j b).val ≠ (j z).val := fun h => (g.proper b bg).2
    (Pe_d.injective_l kp.1 kv.1 elem (Subtype.ext h))
  obtain_dep ⟨s,cs,ns,_⟩ := check_weak_l L kp sep (fun _ _ step x => wf.induction x step) bQ k
  let ρ : Env L 3 := ⟨fun i => [b,k,s].get i,fun _ => b⟩
  let ψ : Formula 1 3 := check_m (.bound 0) (.bound 1) (.bound 2)
  have got := (elem ψ (check_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
    ((check_sat_l L kp.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr cs)
  have cv : Check_d V (j b) (j k) (j s) := (check_sat_l V kv.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp got
  have cm := image_check_l Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I dst (ZF.h_transitive_l I Z hH)) kv Z.1 cv
  let η : Env L 3 := ⟨fun i => [Q,a,t].get i,fun _ => Q⟩
  let ψ' : Formula 1 3 := ng_name_m (.bound 0) (.bound 1) (.bound 2)
  have got' := (elem ψ' (ng_name_m_freeClosed _ _ _ rfl rfl rfl) η).mp
    ((ng_name_sat_l L kp.1 η (.bound 0) (.bound 1) (.bound 2)).mpr canon)
  have nv : Ng_name_d V (j Q) (j a) (j t) :=
    (ng_name_sat_l V kv.1 (image_env_l j η) (.bound 0) (.bound 1) (.bound 2)).mp got'
  have nm := co_slice_ng_image_l CM hw lim wθ hH dst nv
  have forced := co_prepared_rep_force_l CM hw lim wθ hH dst reg wχ kχ hC
    (Q := j Q) (R := j R) (z := j z) (b := j b) (s := j s) (t := j t)
    (by simpa only [hq,hr,hz] using O') b'Q bn (by simpa only [hq] using qC)
    (by simpa only [hk] using cm) (by simpa only [ha] using nm)
  let δ : Env L 6 := ⟨fun i => [Q,R,z,b,s,t].get i,fun _ => Q⟩
  let v : Fin 2 → Term 6 := Fin.cases (.bound 4) (fun _ => .bound 5)
  let Φ := force_at_m co_prepared_rep_m v (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have Φc : Φ.FreeClosed := force_at_closed_l _ _ _ _ _ _ co_prepared_rep_closed_l
    (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
  have sat := (force_at_anchor_sat_l kv.1 co_prepared_rep_m co_prepared_rep_closed_l
    (image_env_l j δ) v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 0)).mpr
    ((forces_env_l kv.1 co_prepared_rep_m co_prepared_rep_closed_l _ _ (Fin.cases rfl (fun _ => rfl)) (j b)).mp forced)
  have pull := (force_at_anchor_sat_l kp.1 co_prepared_rep_m co_prepared_rep_closed_l
    δ v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 0)).mp ((elem Φ Φc δ).mpr sat)
  let ξ : Env L 2 := ⟨Fin.cases s (fun _ => t),fun _ => s⟩
  let ζ : Env E 2 := ⟨Fin.cases w (fun _ => D),fun _ => w⟩
  have sw : Val_d L Q G s w.val := wv.symm ▸ check_ground_val_l L kp sep wf bQ bg cs
  have vals : ∀ τ : Term 2, Val_d L Q G (τ.eval ξ) (τ.eval ζ).val := by
    intro τ
    cases τ with
    | bound i => exact Fin.cases sw (fun _ => tD) i
    | free _ => exact sw
  have forceL := (forces_env_l kp.1 co_prepared_rep_m co_prepared_rep_closed_l _ ξ
    (Fin.cases rfl (fun _ => rfl)) b).mp pull
  exact (val_formula_eval_l O kp sep g wf (ground_setlike_l L) ⟨s,ns⟩
    co_prepared_rep_m co_prepared_rep_closed_l ξ ζ vals).2.mp ⟨b,bg,forceL⟩

end YesMetaZFC.SetTheory.Pmax
