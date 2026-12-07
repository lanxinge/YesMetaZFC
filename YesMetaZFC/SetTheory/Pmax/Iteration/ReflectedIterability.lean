import YesMetaZFC.SetTheory.Pmax.Iteration.ExternalIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.LimitExternalWellFounded
import YesMetaZFC.SetTheory.Pmax.Iteration.LocalTheory
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

section _merged_0_ExternalIterationSyntax
/-! # 原迭代反证的有限参数公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_native_ideal_d / il_native_ideal_m (ω κ J) in M using hE :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isOrdinal_iff(κ) ∧
    Id_ideal_d(κ,J) ∧ Id_nonprincipal_d(κ,J) ∧ Id_precipitous_d(ω,κ,J)⟫

/-- 分割判据和理想性质在同一原根内解释，自然数和临界点是指定的根成员。 -/
noncomputable def il_root_ideal_m {n} (N R ω κ J : Term n) : Formula 1 n :=
  rr_truth_m (𝒞 := kpair_convention_l)
    (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)) N R
    (Fin.cases ω (Fin.cases κ (fun _ => J)))

private theorem il_native_ideal_closed_l :
    (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)).FreeClosed :=
  il_native_ideal_m_freeClosed _ _ _ rfl rfl rfl

@[simp] theorem il_root_ideal_m_freeClosed {n} (N R ω κ J : Term n)
    (hN : N.freeSupport = []) (hR : R.freeSupport = []) (hw : ω.freeSupport = [])
    (hk : κ.freeSupport = []) (hj : J.freeSupport = []) : (il_root_ideal_m N R ω κ J).FreeClosed :=
  rr_truth_closed_l _ il_native_ideal_closed_l N R _ hN hR (Fin.cases hw (Fin.cases hk (fun _ => hj)))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem il_root_ideal_sat_l {n} (ρ : Env M n) (N R ω κ J : Term n) :
    Formula.satisfies ρ (il_root_ideal_m N R ω κ J) ↔
      Rr_truth_d I (N.eval ρ) (R.eval ρ) (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
        (Fin.cases (ω.eval ρ) (Fin.cases (κ.eval ρ) (fun _ => J.eval ρ))) := by
  let v : Fin 3 → Term n := Fin.cases ω (Fin.cases κ (fun _ => J))
  let w : Fin 3 → M.Domain := Fin.cases (ω.eval ρ) (Fin.cases (κ.eval ρ) (fun _ => J.eval ρ))
  refine (rr_truth_sat_l I ρ _ il_native_ideal_closed_l N R v).trans ?_
  have eq : (fun i => (v i).eval ρ) = w :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  exact eq ▸ Iff.rfl

/-- 成员关系根上的统一化证书使用同一实际函数图和原满足关系。 -/
set_predicate Il_uniform_mem_d / il_uniform_mem_m (ω N R κ) in M using I, Z.1 :=
  ⟪∀ E F n r i j f A, Formula.satisfies_isFunctionSpace_iff(E,ω,N) → sfm_sat_l(ω,n,F) →
    r ∈ n → i ∈ ω → j ∈ ω → ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → f ∈ E →
    A ∈ N → A ⊆ κ → (∀ x ∈ A, ∃ y ∈ N, sbin_sat_l(N,R,E,F,n,r,i,j,f,x,y)) →
    ∃ B ∈ N, ∃ C ∈ N, fn0_sat_l(A,C,B) ∧ ∀ x y, rd_entry0_sat_l(x,y,B) →
      sbin_sat_l(N,R,E,F,n,r,i,j,f,x,y)⟫

theorem il_uniform_mem_iff_l {ω N R c κ : M.Domain} (src : Smem_d I c N R) (tr : M.TransitiveSet N)
    (kN : M.mem κ N) : Il_uniform_mem_d Z ω N R κ ↔ Sc_uniform_d I ω N R κ := by
  rw [sc_uniform_mem_l I Z.1 tr src kN]
  constructor
  · intro h E F n r i j f A space code rn iw jw ij fe aN sub total
    obtain_dep ⟨B,bN,C,cN,fn,val⟩ := h E F n r i j f A space code rn iw jw ij fe aN sub total
    exact_pack ⟨B,C,bN,cN,fn,val⟩
  · intro h E F n r i j f A space code rn iw jw ij fe aN sub total
    obtain_dep ⟨B,C,bN,cN,fn,val⟩ := h E F n r i j f A space code rn iw jw ij fe aN sub total
    exact_pack ⟨B,bN,C,cN,fn,val⟩

set_predicate_rule il_root_ideal := il_root_ideal_sat_l

/-- 有限参数记录实际大根、原理想及后继所需的统一化。 -/
set_predicate Il_iter_root_d / il_iter_root_m (ω N c R κ J) in M using Z, I, K, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Smem_d(c,N,R) ∧
    Formula.satisfies_isTransitive_iff(N) ∧ il_root_ideal(N,R,ω,κ,J) ∧
    il_uniform_mem_sat_l(ω,N,R,κ)⟫

/-- 任意原大史、指定行和该行内的实际坏窗口构成一个可反射的公式。 -/
set_predicate Il_iter_descent_d / il_iter_descent_m (ω κ J N c α T Q G H z i b B S a f) in M using Z, I, K, Z.1 :=
  ⟪it_diagram_sat_l(ω,α,T,Q,G) ∧ il_linear0_sat_l(α,T) ∧ (∀ x ∈ z, ⊥) ∧
    rd_entry0_sat_l(z,c,Q) ∧ Il_input_successors_d(ω,α,Q,G,z,κ,J,H) ∧ Il_input_limits_d(α,Q,G) ∧
    i ∈ N ∧ rd_entry0_sat_l(i,b,Q) ∧ Smdl_d(b,B,S) ∧ Il_descent0_d(ω,B,S,a,f)⟫

theorem il_ideal_native_read_l {ω N R c κ J : M.Domain} (src : Smem_d I c N R)
    (tr : M.TransitiveSet N) (wN : M.mem ω N) (kN : M.mem κ N) (jN : M.mem J N) :
    Rr_truth_d I N R (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
      (Fin.cases ω (Fin.cases κ (fun _ => J))) ↔
      Il_native_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let v : Fin 3 → L.Domain := Fin.cases ⟨ω,wN⟩ (Fin.cases ⟨κ,kN⟩ (fun _ => ⟨J,jN⟩))
  have eq : (fun i => (v i).val) = (Fin.cases ω (Fin.cases κ (fun _ => J))) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let φ := il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  rw [← eq]
  have read := rr_truth_native_l I src.1.2.1 φ il_native_ideal_closed_l v
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  exact read.trans (il_native_ideal_sat_l ext ⟨v,fun _ => v 0⟩ (.bound 0) (.bound 1) (.bound 2))

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ExternalIterationSyntax

section _merged_1_ReflectedIterability
/-! # 一般良基母背景中的外部迭代良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Definitional.Project.FirstOrderSemantics InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 外部失败产生背景中的实际下降函数。大根及其逐式局部理论与坏历史一起反射到
    可数初等子模型，继承母背景的良基性后由同一反证排除。 -/
theorem il_history_wf_l {ω N c R α T Q G H z i b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ J)
    (uN : Sc_uniform_d I ω N R κ.val) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zc : Rd_entry_d z c Q) (steps : Il_input_successors_d Z ω α Q G z κ.val J.val H)
    (limits : Il_input_limits_d Z α Q G) (iN : M.mem i N) (ib : Rd_entry_d i b Q) (dst : Smdl_d I b B S) :
    WellFounded (smdl_structure_l I (R := S) dst.2.1).mem := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨kp,_,rank,_,_,_⟩ := il_source_theory_l Z wf hw src trN theory
  have hi := (diag.model_domain i).mpr ⟨b,ib⟩
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear hz ((diag.model_domain z).mpr ⟨c,zc⟩) hi
  obtain_dep ⟨η,a,ηa,_,window⟩ := il_diagram_bad_window_l Z hw hz diag zc steps limits linear
    κ.property J.property src.1 kp rank zp ib dst bad
  have raw : ¬ WellFounded (fun x y : {x // M.mem x B ∧ Rd_entry_d x a S} => Rd_entry_d x.val y.val S) := by
    intro good
    let f (x : {x : (smdl_structure_l I (R := S) dst.2.1).Domain // Rd_entry_d x.val a S}) :
        {x // M.mem x B ∧ Rd_entry_d x a S} := ⟨x.val.val,x.val.property,x.property⟩
    exact window (InvImage.wf f good)
  obtain_dep ⟨f,down⟩ := il_external_window_descent_l Z hw (ZFC.dc_l I CM hw) wf raw
  let v : Fin 18 → M.Domain := fun k => [ω,N,c,R,κ.val,J.val,α,T,Q,G,H,z,i,b,B,S,a,f].get k
  obtain_dep ⟨C,elem,params,ext,en,onto⟩ := countable_parameters_l M CM.1 v
  let F := reduct C.structure_m
  have CF : F.Models ZFC := (submodel_models_l C elem CM.1 ZFC).mpr CM
  let W := ZFC.models_zf_l CF
  let I' := kp_pair_l (ZF.modelsKP W)
  have wfF : WellFounded F.mem := InvImage.wf Subtype.val wf
  let ρ : Env F 18 := ⟨fun k => ⟨v k,params k⟩,fun _ => en 0⟩
  let σ := submodel_env_l C ρ
  have pull {φ : Formula 1 18} (closed : φ.FreeClosed) : Formula.satisfies σ φ → Formula.satisfies ρ φ :=
    (submodel_formula_l C elem CM.1 ext φ closed ρ).mpr
  have root : Il_iter_root_d Z ω N c R κ.val J.val :=
    ⟨hw,src,trN,(il_ideal_native_read_l Z src trN wN κ.property J.property).mpr
      ⟨wω,oκ,ideal,points,prec⟩,(il_uniform_mem_iff_l Z src trN κ.property).mpr uN⟩
  have hist : Il_iter_descent_d Z ω κ.val J.val N c α T Q G H z i b B S a f :=
    ⟨diag,(il_linear0_iff_l Z.1).mpr ⟨diag.order,linear⟩,hz,zc,steps,limits,iN,ib,dst,down⟩
  have root' : Il_iter_root_d W (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) := by
    let ψ := il_iter_root_m (.bound (0 : Fin 18)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    have old := (il_iter_root_sat_l Z σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr root
    exact (il_iter_root_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      (pull (φ := ψ) (il_iter_root_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) old)
  have hist' : Il_iter_descent_d W (ρ.bound 0) (ρ.bound 4) (ρ.bound 5) (ρ.bound 1) (ρ.bound 2)
      (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11) (ρ.bound 12)
      (ρ.bound 13) (ρ.bound 14) (ρ.bound 15) (ρ.bound 16) (ρ.bound 17) := by
    let ψ := il_iter_descent_m (.bound (0 : Fin 18)) (.bound 4) (.bound 5) (.bound 1) (.bound 2) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)
    have old := (il_iter_descent_sat_l Z σ (.bound 0) (.bound 4) (.bound 5) (.bound 1) (.bound 2) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)).mpr hist
    exact (il_iter_descent_sat_l W ρ (.bound 0) (.bound 4) (.bound 5) (.bound 1) (.bound 2) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
      (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)).mp
      (pull (φ := ψ) (il_iter_descent_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) old)
  obtain_dep ⟨hw',src',tr',native,uni⟩ := root'
  obtain_dep ⟨diag',shape,hz',zc',steps',limits',iN',ib',dst',down'⟩ := hist'
  have wN' := native.1 0
  have kN' := native.1 1
  have jN' := native.1 2
  obtain_dep ⟨wω',oκ',id',points',prec'⟩ := (il_ideal_native_read_l W src' tr' wN' kN' jN').mp native
  let nM : Nonempty {x // M.mem x N} := ⟨⟨ω,wN⟩⟩
  let nF : Nonempty {x // F.mem x (ρ.bound 1)} := ⟨⟨ρ.bound 0,wN'⟩⟩
  have theory' : (smdl_structure_l I' (R := ρ.bound 3) src'.1.2.1).Models Il_source_axiom_d := by
    refine ⟨smem_ext_l I' src'.1 src'.2 tr' W.1,fun s hs => ?_⟩
    let τ : Env (rt_model_l N nM) 0 := ⟨Fin.elim0,fun _ => ⟨ω,wN⟩⟩
    let ψ := lr_rel_m s.formula (.bound (1 : Fin 18)) Fin.elim0
    have before := (smem_formula_l I src nM s.formula τ).mpr
      ((Structure.satisfiesSentence_iff _ s).mp (theory.2 s hs) τ.free)
    have sat : Formula.satisfies σ ψ :=
      (sc_relative_sat_l trN nM s.formula s.freeClosed τ σ (.bound 1) Fin.elim0 rfl (fun k => Fin.elim0 k)).mpr before
    have after := pull (lr_rel_closed_l _ s.freeClosed (.bound 1) Fin.elim0 rfl (fun k => Fin.elim0 k)) sat
    refine (Structure.satisfiesSentence_iff _ s).mpr fun g => ?_
    let η : Env (rt_model_l (ρ.bound 1) nF) 0 := ⟨Fin.elim0,g⟩
    exact (smem_formula_l I' src' nF s.formula η).mp
      ((sc_relative_sat_l tr' nF s.formula s.freeClosed η ρ (.bound 1) Fin.elim0 rfl (fun k => Fin.elim0 k)).mp after)
  obtain_dep ⟨kp',weak',rank',covers',th',cuts'⟩ := il_source_theory_l W wfF hw' src' tr' theory'
  have u' := (il_uniform_mem_iff_l W src' tr' kN').mp uni
  have good := il_external_history_wf_l CF wfF en onto hw' src' tr'
    kp' weak' rank' covers' cuts' th' wω' ⟨ρ.bound 4,kN'⟩ ⟨ρ.bound 5,jN'⟩ oκ' id' points' prec' u'
    diag' ((il_linear0_iff_l W.1).mp shape).2 hz' zc' steps' limits' iN' ib' dst'
  exact il_descent0_not_wf_l W hw' dst' down' good

/-- 原大根包含母背景的全部可数序数即足够。末行的下降列若存在，
    会在母背景中选出可数个代表阶段，并被拉回到其中一个较早行。 -/
theorem il_history_omega1_wf_l {ω N c R α T Q G H z Ω b B S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (src : Smem_d I c N R) (trN : M.TransitiveSet N)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d) {wN : M.mem ω N}
    (wω : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wN⟩)
    (κ J : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (oκ : (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal κ)
    (ideal : Id_ideal_d κ J) (points : Id_nonprincipal_d κ J)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ κ J)
    (uN : Sc_uniform_d I ω N R κ.val) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zc : Rd_entry_d z c Q) (steps : Il_input_successors_d Z ω α Q G z κ.val J.val H)
    (limits : Il_input_limits_d Z α Q G) (hfΩ : M.IsHartogsNumber I Ω ω)
    (inside : M.MemberSubset Ω N) (db : Rd_entry_d Ω b Q) (dst : Smdl_d I b B S) :
    WellFounded (smdl_structure_l I (R := S) dst.2.1).mem := by
  obtain_dep ⟨f,id⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hfΩ.2 ω (hw.isOrdinal K)).mpr ⟨f,id.1⟩
  have cof := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw, f, id.1⟩ hfΩ
  exact il_limit_diagram_wf_l CM wf hw cof wΩ diag linear limits db dst
    (fun j a X W hj ja row => il_history_wf_l CM wf hw src trN theory
      wω κ J oκ ideal points prec uN diag linear hz zc steps limits (inside j hj) ja row)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ReflectedIterability
