import YesMetaZFC.SetTheory.Pmax.Condition.PreparationRepresentatives
import YesMetaZFC.SetTheory.Pmax.Iteration.SectionTheory

/-! # 规范小壳名称的实际全部理论 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable abbrev co_small_sentence_m (s : Sentence) : Formula 1 1 := lr_rel_m s.formula .newest Fin.elim0

theorem co_small_sentence_closed_l (s : Sentence) : (co_small_sentence_m s).FreeClosed :=
  lr_rel_closed_l _ s.freeClosed _ _ rfl (fun i => Fin.elim0 i)

private noncomputable def co_small_force_data_m {d} (v : Fin 10 → Term d) : Formula 1 d :=
  .conj (Formula.isOmega (v 0)) (.conj (.mem (v 0) (v 1))
    (.conj (Formula.isRegularCardinal kpair_convention_l (v 1)) (.conj (Formula.isTransitive (v 2))
    (.conj (h_m (𝒞 := kpair_convention_l) (v 1) (v 3)) (.conj (.mem (v 4) (v 3))
    (.conj (ng_name_m (v 4) (v 2) (v 8)) (.conj (ng_name_m (v 4) (v 3) (v 9)) (.mem (v 9) (v 2)))))))))

private theorem co_small_force_data_closed_l {d} (v : Fin 10 → Term d) (h : ∀ i, (v i).freeSupport = []) :
    (co_small_force_data_m v).FreeClosed := by
  exact_pack ⟨Formula.isOmega_freeClosed _ (h 0),⟨h 0,h 1⟩,Formula.isRegularCardinal_freeClosed _ _ (h 1),
    Formula.isTransitive_freeClosed _ (h 2),h_m_freeClosed _ _ (h 1) (h 3),⟨h 4,h 3⟩,
    ng_name_m_freeClosed _ _ _ (h 4) (h 2) (h 8),ng_name_m_freeClosed _ _ _ (h 4) (h 3) (h 9),h 9,h 2⟩

private theorem co_small_force_data_sat_l (I₀ : kpair_convention_l.Interpretation M) (ext : Extensional M)
    {d} (η : Env M d) (u : Fin 10 → Term d) :
    Formula.satisfies η (co_small_force_data_m u) ↔
      let v i := (u i).eval η
      M.IsOmega (v 0) ∧ M.mem (v 0) (v 1) ∧ M.IsRegularCardinal I₀ (v 1) ∧
      M.TransitiveSet (v 2) ∧ H_d I₀ (v 1) (v 3) ∧ M.mem (v 4) (v 3) ∧
      Ng_name_d M (v 4) (v 2) (v 8) ∧ Ng_name_d M (v 4) (v 3) (v 9) ∧ M.mem (v 9) (v 2) := by
  simp only [co_small_force_data_m,Formula.satisfies_conj_iff,Formula.satisfies_isOmega_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_isRegularCardinal_iff I₀ ext,Formula.satisfies_isTransitive_iff,h_sat_l I₀ ext,ng_name_sat_l M ext]

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原大壳的内部力迫中，规范小壳的值满足每一条正则遗传片段的句子。 -/
theorem co_small_sentence_force_l {ω χ θ H c S C : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H) (src : Smem_d I c H S)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hC : H_d I χ C)
    {Q R z b t : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M Q.val R.val z.val) (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val)
    (qC : M.mem Q.val C) (ct : Ng_name_d M Q.val C t.val) (s : Sentence) (valid : Il_regular_sentence_d.{u} s) :
    Forces_d _ Q R z (co_small_sentence_m s) ⟨fun _ => t,fun _ => Q⟩ b := by
  obtain_dep ⟨a,ha⟩ := ng_name_exists_l M Z Q.val H
  let ρ : Env M 10 := ⟨fun i => [ω,χ,H,C,Q.val,R.val,z.val,b.val,a,t.val].get i,fun _ => a⟩
  let u : Fin 10 → Term 10 := .bound
  let f : Fin 2 → Term 10 := Fin.cases (.bound 8) (fun _ => .bound 9)
  let α := co_small_force_data_m u
  let ψ := co_small_sentence_m s
  have ψc := co_small_sentence_closed_l s
  let φ := lr_rel_m ψ (.bound 0) (fun i => .bound i.succ)
  have closed : φ.FreeClosed := lr_rel_closed_l _ ψc _ _ rfl (fun _ => rfl)
  have proof (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (η : Env N 10)
      (O : Cond_order_d N (η.bound 4) (η.bound 5) (η.bound 6)) (premise : Formula.satisfies η α)
      {G : N.Domain → Prop} (g : Generic_d N (η.bound 4) (η.bound 5) (η.bound 6) G) (bg : G (η.bound 7))
      (ξ : Env (extension_l N ZN (η.bound 4) (η.bound 5) (η.bound 6) G) 2)
      (q : ∀ i, Qval_d N (η.bound 4) (η.bound 5) (η.bound 6) G ((f i).eval η) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let I' := kp_pair_l (ZF.modelsKP ZN)
    let E := extension_l N ZN (η.bound 4) (η.bound 5) (η.bound 6) G
    let ZE := preserves_zf_l O ZN g
    let J := kp_pair_l (ZF.modelsKP ZE)
    obtain_dep ⟨hw,wχ,reg,tr,hC,qC,ha,ct,tH⟩ := (co_small_force_data_sat_l I' CN.1 η u).mp premise
    obtain_dep ⟨e,ev,ef,ei⟩ := check_map_l O ZN g bg
    have get := ng_value_l O ZN g ha (q 0)
    obtain_dep ⟨reg',layer⟩ := h_generic_l O CN g hw reg wχ hC qC bg e ei ef ev (ng_value_l O ZN g ct (q 1))
    have wE := image_omega_l (hEN := ZE.1) e ei ef ZN (internal_foundation_l O ZN g) hw
      (fun A => KP.difference_exists_d (ZF.modelsKP ZE) A (e (η.bound 0)))
    have wχ' := (image_member_l e ei ef).mpr wχ
    let D := ξ.bound 1
    let Y := ξ.bound 0
    have wD := ZF.h_ordinal_l J ZE reg'.isLimitOrdinal layer wχ'
    obtain_dep ⟨c,R,model⟩ := smdl_membership_l J ZE ⟨e (η.bound 0),wD⟩
    let nD : Nonempty {x : E.Domain // E.mem x D} := ⟨⟨e (η.bound 0),wD⟩⟩
    let ζ : Env (rt_model_l D nD) 0 := ⟨Fin.elim0,fun _ => ⟨e (η.bound 0),wD⟩⟩
    have sat := (smem_formula_l J model nD s.formula ζ).mpr ((Structure.satisfiesSentence_iff _ s).mp
      (valid E (preserves_zfc_l O CN g) wE reg' wχ' layer model) ζ.free)
    let D₀ : {x : E.Domain // E.mem x Y} := ⟨D,(get _).mpr ⟨η.bound 9,tH,q 1⟩⟩
    let nY : Nonempty {x : E.Domain // E.mem x Y} := ⟨D₀⟩
    let L := rt_model_l Y nY
    let σ : Env L 1 := ⟨fun _ => D₀,fun _ => D₀⟩
    let τ := image_env_l (M := L) (N := E) Subtype.val σ
    have trY := ng_transitive_l O ZN g tr get
    have inE : Formula.satisfies τ ψ := (sc_relative_sat_l (ZF.h_transitive_l J ZE layer) nD s.formula s.freeClosed
      ζ τ .newest Fin.elim0 rfl (fun i => Fin.elim0 i)).mpr sat
    have inY := (rt_model_delta_l trY nY (lr_rel_delta_l s.formula .newest Fin.elim0) σ).mpr inE
    exact (sc_relative_sat_l trY nY ψ ψc σ ξ (.bound 0) (fun i => .bound i.succ)
      rfl (Fin.cases rfl (fun i => Fin.elim0 i))).mpr inY
  have input : Formula.satisfies ρ α := (co_small_force_data_sat_l I Z.1 ρ u).mpr
    ⟨hw,wχ,reg,ZF.h_transitive_l I Z hH,hC,qC,ha,ct,t.property⟩
  have forced := forces_of_countable_generics_l (Γ := ZFC) φ closed α (co_small_force_data_closed_l u (fun _ => rfl))
    f (.bound 4) (.bound 5) (.bound 6) (.bound 7) (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) rfl rfl rfl rfl
    (fun N ZN CN _ η O _ _ _ yes G g bg ξ q => proof N CN ZN η O yes g bg ξ q)
    Z CM ρ O (Fin.cases ha.1 (fun _ => ct.1)) bQ bz input
  let ξ : Env M 2 := ⟨Fin.cases a (fun _ => t.val),fun _ => a⟩
  have native := (forces_env_l Z.1 φ closed _ ξ (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) b.val).mp forced
  exact co_slice_force_l CM hw lim wθ hH src O bQ bz ha ψ ψc ⟨fun _ => t,fun _ => Q⟩ (fun _ => ct.1) native

/-- 通过原回嵌反射小壳句子，再用准备档案中同一个规范名称和原滤子读值。 -/
theorem co_small_sentence_collapse_l {ω χ θ H C N c d S T f Q' R' z' : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hH : H_d I θ H)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hC : H_d I χ C)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H f)
    {Q R z b t a : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    (qf : Rd_entry_d Q.val Q' f) (rf : Rd_entry_d R.val R' f) (zf : Rd_entry_d z.val z' f)
    (af : Rd_entry_d a.val C f) (O' : Cond_order_d M Q' R' z') (qC : M.mem Q' C) (canon : Ng_name_d _ Q a t)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b) :
    let L := smdl_structure_l I (R := T) src.1.2.1
    let E := ext_structure_l (il_weak_names_l kp wf Q) G
    ∀ D : E.Domain, Val_d L Q G t D.val → ∀ s, Il_regular_sentence_d.{u} s →
      Formula.satisfies (⟨fun _ => D,fun _ => D⟩ : Env E 1) (co_small_sentence_m s) := by
  intro L E D tD s valid
  let V := smdl_structure_l I (R := S) dst.1.2.1
  have kv := mh_h_kp_l CM hw lim wθ hH dst
  obtain_dep ⟨j,elem,graph⟩ := map.project_l I Z hw src.1 dst.1
  have eq {x : L.Domain} {u} (h : Rd_entry_d x.val u f) : (j x).val = u :=
    map.1.1.1.2 _ _ _ (graph x) h
  have b'Q := (map.member_l I Z hw src dst (graph b) (graph Q)).mp
    ((smem_member_l I src.1 src.2 b Q).mp (g.proper b bg).1)
  have bn : (j b).val ≠ (j z).val := fun h => (g.proper b bg).2 (Pe_d.injective_l kp.1 kv.1 elem (Subtype.ext h))
  let η : Env L 3 := ⟨fun i => [Q,a,t].get i,fun _ => Q⟩
  let ψ : Formula 1 3 := ng_name_m (.bound 0) (.bound 1) (.bound 2)
  have nv : Ng_name_d V (j Q) (j a) (j t) := (ng_name_sat_l V kv.1 (image_env_l j η) (.bound 0) (.bound 1) (.bound 2)).mp
    ((elem ψ (ng_name_m_freeClosed _ _ _ rfl rfl rfl) η).mp ((ng_name_sat_l L kp.1 η (.bound 0) (.bound 1) (.bound 2)).mpr canon))
  have forced := co_small_sentence_force_l CM hw lim wθ hH dst reg wχ hC
    (Q := j Q) (R := j R) (z := j z) (b := j b) (t := j t) (by simpa only [eq qf,eq rf,eq zf] using O')
    b'Q bn (by simpa only [eq qf] using qC) (by simpa only [eq af] using co_slice_ng_image_l CM hw lim wθ hH dst nv) s valid
  let δ : Env L 5 := ⟨fun i => [Q,R,z,b,t].get i,fun _ => Q⟩
  let v : Fin 1 → Term 5 := fun _ => .bound 4
  let φ := co_small_sentence_m s
  have closed := co_small_sentence_closed_l s
  let Φ := force_at_m φ v (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have Φc : Φ.FreeClosed := force_at_closed_l _ _ _ _ _ _ closed (fun _ => rfl) rfl rfl rfl rfl
  have sat := (force_at_anchor_sat_l kv.1 φ closed (image_env_l j δ) v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 0)).mpr forced
  have pull := (force_at_anchor_sat_l kp.1 φ closed δ v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 0)).mp
    ((elem Φ Φc δ).mpr sat)
  let ξ : Env L 1 := ⟨fun _ => t,fun _ => t⟩
  let ζ : Env E 1 := ⟨fun _ => D,fun _ => D⟩
  have values : ∀ τ : Term 1, Val_d L Q G (τ.eval ξ) (τ.eval ζ).val := by
    intro τ
    cases τ <;> exact tD
  have forceL := (forces_env_l kp.1 φ closed (⟨fun _ => t,fun _ => Q⟩ : Env L 1) ξ (fun _ => rfl) b).mp pull
  exact (val_formula_eval_l O kp sep g wf (ground_setlike_l L) ⟨t,canon.1⟩ φ closed ξ ζ values).2.mp ⟨b,bg,forceL⟩

end YesMetaZFC.SetTheory.Pmax
