import YesMetaZFC.SetTheory.Stationary.CountableLimitEM
import YesMetaZFC.SetTheory.Stationary.FullNamePool
import YesMetaZFC.Model.SetTheory.EM.BlueprintImage
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Truth.Truth

/-! # 共同相对层上的 sharp 读取与地面分离名字 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}}

section
variable (z : M.Models ZF)

/-- 固定比较高度后，sharp 成员由实际短层上的完整 club 蓝图读取。 -/
set_predicate Cr_sharp_d / cr_sharp_m (ω A δ t) in M using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) :=
  ⟪∃ S X c R H J,
    Tc_d(A, S) ∧ ja_value_sat_l(S, δ, X) ∧ Smem_d(c, X, R) ∧
    Oc_club_d(δ, H) ∧ cr_ind_sat_l(ω, c, X, A, H) ∧ cr_tasks_sat_l(ω, A, J) ∧
    t ∈ J ∧ bp_truth_sat_l(ω, c, X, A, A, H, t)⟫

end

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 短层实际见证确定唯一的逐码读法。另一份候选见证的集合先实际分离，
    再在同一相对层上用两个 club 比较。 -/
theorem cr_sharp_read_l {ω A δ S X c R H J D : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (tc : Tc_d A S) (lev : Ja_value_d S δ X) (src : Smem_d I c X R)
    (club : Oc_club_d δ H) (ind : Mc_indiscernible_d I ω c X A A H)
    (tasks : Cr_task_domain_d I ω A J) (bp : Bp_set_d I ω c X A A H J D) :
    ∀ t, Cr_sharp_d z ω A δ t ↔ M.mem t D := by
  intro t
  constructor
  · rintro ⟨S',X',c',R',K,J',tc',lev',src',club',ind',tasks',tJ',truth⟩
    have e := tc_unique_l z.1 tc tc'
    subst S'
    obtain_dep ⟨E,bp'⟩ := bp_exists_l I z ω c' X' A A K J'
    obtain_dep ⟨C,Q,T,hC,hQ,hT,hJ⟩ := tasks
    obtain_dep ⟨C',Q',T',hC',hQ',hT',hJ'⟩ := tasks'
    have eq := bp_relative_club_eq_l z hw above reg lev lev' src src' hC hC' hQ hQ' hT hT' hJ hJ' club club' bp bp' ind ind'
    exact eq.symm ▸ (bp' t).mpr ⟨tJ',truth⟩
  · intro ht
    exact_pack ⟨S,X,c,R,H,J,tc,lev,src,club,ind,tasks,(bp t).mp ht⟩

/-- 原地面在实际任务名池上按强迫真值分离。所形成的名字只使用池中的名字和原条件。 -/
theorem cr_sharp_name_l {P R b W : M.Domain} (names : ∀ τ, M.mem τ W → Name_d M P τ)
    (ω A δ : M.Domain) : ∃ τ, Name_d M P τ ∧
      (∀ v, M.mem v τ → ∃ s p, M.mem s W ∧ M.mem p P ∧ KPair_d M v s p) ∧
      ∀ {G : M.Domain → Prop} (O : Cond_order_d M P R b) (gen : Generic_d M P R b G),
        let E := extension_l M z P R b G
        ∀ {ω' A' δ' D : E.Domain}, Qval_d M P R b G ω ω' → Qval_d M P R b G A A' →
          Qval_d M P R b G δ δ' → Qval_d M P R b G τ D → ∀ x : E.Domain,
          E.mem x D ↔ (∃ s, M.mem s W ∧ Qval_d M P R b G s x) ∧
            Cr_sharp_d (preserves_zf_l O z gen) ω' A' δ' x := by
  let σ : Env M 3 := ⟨fun i => [ω,A,δ].get i, fun _ => ω⟩
  let φ : UnarySchema 3 := { code := closedₛ cr_sharp_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ := ((σ.push P).push R).push b
  let v : Fin 4 → Term 8 := Fin.cases (.bound 1) (fun i => .bound ⟨i.val+5,by omega⟩)
  let ψ : BinarySchema 6 := {
    code := closedₛ[force_at_closed_l _ _ _ _ _ _ φ.code.closed (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl] force_at_m φ.code.erase v (.bound 4) (.bound 3) (.bound 2) .newest }
  have read s p : ψ.denote ρ s p ↔ Forces_d M P R b φ.code.erase (σ.push s) p := by
    have he : (⟨fun i => (v i).eval ((ρ.push s).push p),((ρ.push s).push p).free⟩ : Env M 4) = σ.push s :=
      congrArg (fun a => (⟨a,σ.free⟩ : Env M 4)) (funext (Fin.cases rfl (fun _ => rfl)))
    simp only [ψ,schema_eval,force_at_sat_l,he]
    rfl
  obtain_dep ⟨τ,nt,marks,entries⟩ := name_comp_l M z ψ ρ P W names
  refine ⟨τ,nt,fun v hv => ?_,?_⟩
  · obtain_dep ⟨s,p,hs,hp,pair,_⟩ := (marks v).mp hv
    exact ⟨s,p,hs,hp,pair⟩
  intro G O gen E ω' A' δ' D wv av dv vD x
  let η : Env E 3 := ⟨fun i => [ω',A',δ'].get i,fun _ => ω'⟩
  have env : Env_val_d z σ η := by
    intro t
    cases t with
    | bound i => exact Fin.cases wv (Fin.cases av (Fin.cases dv (fun j => Fin.elim0 j))) i
    | free _ => exact wv
  have sat y : φ.denote η y ↔ Cr_sharp_d (preserves_zf_l O z gen) ω' A' δ' y := readₛ cr_sharp_sat_l _ _ _ _ _ _
  constructor
  · intro hx
    obtain_dep ⟨s,p,sp,hp,sx⟩ := (qval_mem_l O z gen vD).mp hx
    obtain_dep ⟨hs,_,ep⟩ := (entries s p).mp sp
    exact ⟨⟨s,hs,sx⟩,(sat x).mp ((UnarySchema.denote_iff φ η x).mpr
      ((forcing_truth_l O z gen φ.code.erase φ.code.closed (σ.push s) (η.push x)
        (env_val_push_l z env sx)).mp ⟨p,hp,(read s p).mp ep⟩))⟩
  · rintro ⟨⟨s,hs,sx⟩,h⟩
    obtain_dep ⟨p,hp,ep⟩ := (forcing_truth_l O z gen φ.code.erase φ.code.closed (σ.push s) (η.push x)
      (env_val_push_l z env sx)).mpr ((UnarySchema.denote_iff φ η x).mp ((sat x).mpr h))
    exact (qval_mem_l O z gen vD).mpr ⟨s,p,(entries s p).mpr ⟨hs,(gen.proper p hp).1,(read s p).mpr ep⟩,hp,sx⟩

/-- 短层上的实际证书，所有域、码、蓝图集合和 club 枚举均在同一个背景中。 -/
noncomputable def Cr_sharp_at_d (ω A δ D H g : M.Domain) : Prop :=
  ∃ S X c R J,
    M.IsOmega ω ∧ M.mem ω δ ∧ Tc_d A S ∧
    (∀ x, M.mem x A → Fn0_d ω ω x) ∧ (∃ x, M.mem x A) ∧
    Ja_value_d S δ X ∧ Smem_d I c X R ∧ Cr_task_domain_d I ω A J ∧
    Oc_club_d δ H ∧ M.IsSetFunctionFromTo I g δ H ∧ M.IsIncreasingOrdinalSequence I g δ ∧
    Bp_set_d I ω c X A A H J D ∧ Mc_indiscernible_d I ω c X A A H

noncomputable def Cr_sharp_club_d (ω A δ D : M.Domain) : Prop := ∃ H g, Cr_sharp_at_d z ω A δ D H g

/-- 完整短层证书在每个码上读取同一个实际蓝图，包含任务域外的码。 -/
theorem Cr_sharp_club_d.read_l {ω A δ D : M.Domain} (h : Cr_sharp_club_d z ω A δ D)
    (reg : M.IsRegularCardinal I δ) (r : M.Domain) : Cr_sharp_d z ω A δ r ↔ M.mem r D := by
  obtain_dep ⟨_,_,_,_,_,_,_,hw,above,tc,_,_,lev,src,tasks,club,_,_,bp,ind⟩ := h
  exact cr_sharp_read_l z hw above reg tc lev src club ind tasks bp r

/-- 两份实际项模型的短层证书在同一背景内给出逐字相同的蓝图。 -/
theorem Cr_sharp_club_d.eq_l {ω A δ D₀ D₁ : M.Domain} (reg : M.IsRegularCardinal I δ)
    (h : Cr_sharp_club_d z ω A δ D₀) (k : Cr_sharp_club_d z ω A δ D₁) : D₀ = D₁ := by
  obtain_dep ⟨H,g,S,X,c,R,J,hw,above,tc,_,_,lev,src,tasks,club,_,_,bp,ind⟩ := h
  obtain_dep ⟨H',g',S',X',c',R',J',_,_,tc',_,_,lev',src',tasks',club',_,_,bp',ind'⟩ := k
  have eq := tc_unique_l z.1 tc tc'
  subst S'
  obtain_dep ⟨C,Q,T,hC,hQ,hT,hJ⟩ := tasks
  obtain_dep ⟨C',Q',T',hC',hQ',hT',hJ'⟩ := tasks'
  exact bp_relative_club_eq_l z hw above reg lev lev' src src' hC hC' hQ hQ' hT hT' hJ hJ' club club' bp bp' ind ind'

/-- 满成员嵌入将实际的短层、相对基集、任意内部公式的蓝图与原 club 一并送入共同背景。 -/
theorem Cr_sharp_at_d.image_l (zN : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω A δ D H g : M.Domain} (h : Cr_sharp_at_d z ω A δ D H g) :
    Cr_sharp_at_d zN (e ω) (e A) (e δ) (e D) (e H) (e g) := by
  let kp := ZF.modelsKP z
  let kN := ZF.modelsKP zN
  let K := kp_pair_l kN
  obtain_dep ⟨S,X,c,R,J,hw,above,tc,funA,neA,lev,src,tasks,club,en,inc,bp,ind⟩ := h
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have hwN := image_omega_l (hEN := zN.1) e ei ef z (fun _ => KP.mem_minimal_exists_d kN) hw
    (fun T => KP.difference_exists_d kN T (e ω))
  have od := inc.1.1.1
  obtain_dep ⟨C,Q,S',P,T,J',A',F,family⟩ := mc_family_exists_l z hw δ c X A A
  have eq := tasks.unique_l z.1 (show Cr_task_domain_d I ω A J' from
    ⟨C,Q,T,family.codes,family.params,family.labels,family.domain⟩)
  subst J'
  have ord := ja_ordinal_subset_l (ZF.models_kpi_l z) tc.1 od lev
  have ht : M.MemberSubset H X := fun x hx => ord x (club.1.1 x hx)
  have hB : M.MemberSubset A X := fun x hx => ja_seed_l S (ZF.models_kpi_l z) lev x (tc.1 _ tc.2.1 _ hx)
  have hu := ja_seed_l S (ZF.models_kpi_l z) lev A tc.2.1
  have ⟨bpN,indN⟩ := bp_full_image_l z zN e ei ef hw hwN src.1 hB hu od club.1.1 ht family bp ind en inc
    (od.transitive ω above)
  have clubN : Oc_club_d (e δ) (e H) := by
    let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => H),fun _ => δ⟩
    exact (oc_club_sat_l (image_env_l e ρ) (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (oc_club_delta_l (.bound 0 : Term 2) (.bound 1)) ρ).mp
        ((oc_club_sat_l ρ (.bound 0) (.bound 1)).mpr club))
  have tasksN : Cr_task_domain_d K (e ω) (e A) (e J) :=
    ⟨e C,e Q,e T,image_scode_l e ei ef z zN hw hwN family.codes,image_fseq_l z zN e ei ef hw hwN family.params,
      image_product_l e ei ef family.labels,image_product_l e ei ef family.domain⟩
  have rN x (hx : N.mem x (e A)) : Fn0_d (e ω) (e ω) x := by
    obtain ⟨y,hy,rfl⟩ := (ef A x).mp hx
    let ρ : Env M 3 := ⟨fun i => [ω,ω,y].get i,fun _ => ω⟩
    exact (fn0_sat_l zN.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).mp
        ((fn0_sat_l z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr (funA y hy)))
  exact_pack ⟨e S,e X,e c,e R,e J,hwN,em.mpr above,
    real_tc_image_l kp zN.1 e ei ef (hw.transitive kp) funA neA tc,rN,
    neA.elim (fun x hx => ⟨e x,em.mpr hx⟩),ja_value_image_l e ei ef lev,image_smem_l e ei ef kp kN src,tasksN,clubN,
    image_function_l e ei ef en,(bp_inc_image_l z zN e ei ef en od (fun x hx => od.mem (club.1.1 x hx))).mp inc,bpN,indN⟩

theorem Cr_sharp_club_d.image_l (zN : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω A δ D : M.Domain} (h : Cr_sharp_club_d z ω A δ D) : Cr_sharp_club_d zN (e ω) (e A) (e δ) (e D) := by
  obtain_dep ⟨H,g,h⟩ := h
  exact ⟨e H,e g,Cr_sharp_at_d.image_l z zN e ei ef h⟩

/-- 反向只需要短层的种子与 club 枚举属于原模型。层、任务域和蓝图都在原模型内重新构造，
    随后由原真值运输识别其像。 -/
theorem cr_sharp_reflect_l (zN : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω A δ H g : M.Domain} {S' X' c' R' J' D' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (above : M.mem ω δ) (ord : M.IsOrdinal δ)
    (reals : ∀ x, M.mem x A → Fn0_d ω ω x) (ne : ∃ x, M.mem x A)
    (tc' : Tc_d (e A) S') (lev' : Ja_value_d S' (e δ) X')
    (src' : Smem_d (kp_pair_l (ZF.modelsKP zN)) c' X' R')
    (tasks' : Cr_task_domain_d (kp_pair_l (ZF.modelsKP zN)) (e ω) (e A) J')
    (club' : Oc_club_d (e δ) (e H))
    (en' : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zN)) (e g) (e δ) (e H))
    (inc' : N.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP zN)) (e g) (e δ))
    (bp' : Bp_set_d (kp_pair_l (ZF.modelsKP zN)) (e ω) c' X' (e A) (e A) (e H) J' D')
    (ind' : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP zN)) (e ω) c' X' (e A) (e A) (e H)) :
    ∃ D, Cr_sharp_at_d z ω A δ D H g ∧ e D = D' := by
  let kp := ZF.modelsKP z
  let kN := ZF.modelsKP zN
  let K := kp_pair_l kN
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l I z A
  have sEq := tc_unique_l zN.1 (real_tc_image_l kp zN.1 e ei ef (hw.transitive kp) reals ne tc) tc'
  subst S'
  obtain_dep ⟨X,lev⟩ := ja_value_exists_l S (ZF.models_kpi_l z) δ
  have xEq := ja_value_unique_l (e S) (ZF.models_kpi_l zN) (ja_value_image_l e ei ef lev) lev'
  subst X'
  let kpi := ZF.models_kpi_l z
  have uX := ja_seed_l S kpi lev A tc.2.1
  have AX : M.MemberSubset A X := fun x hx => ja_seed_l S kpi lev x (tc.1 A tc.2.1 _ hx)
  obtain_dep ⟨c,R,left,mem⟩ := smdl_membership_l I z ⟨A,uX⟩
  let src : Smem_d I c X R := ⟨left,mem⟩
  obtain_dep ⟨ce,re⟩ := smem_unique_l K zN.1 (image_smem_l e ei ef kp kN src) src'
  subst c' R'
  obtain_dep ⟨C,Q,S₀,P,T,J,L,F,family⟩ := mc_family_exists_l z hw δ c X A A
  have tN : Cr_task_domain_d K (e ω) (e A) (e J) :=
    ⟨e C,e Q,e T,image_scode_l e ei ef z zN hw hw' family.codes,image_fseq_l z zN e ei ef hw hw' family.params,
      image_product_l e ei ef family.labels,image_product_l e ei ef family.domain⟩
  have eq := tN.unique_l zN.1 tasks'
  subst J'
  have club : Oc_club_d δ H := by
    let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => H),fun _ => δ⟩
    exact (oc_club_sat_l ρ (.bound 0) (.bound 1)).mp
      ((delta0_image_l e ei ef (oc_club_delta_l (.bound 0 : Term 2) (.bound 1)) ρ).mpr
        ((oc_club_sat_l (image_env_l e ρ) (.bound 0) (.bound 1)).mpr club'))
  have en : M.IsSetFunctionFromTo I g δ H := by
    let ρ : Env M 3 := ⟨fun i => [δ,H,g].get i,fun _ => δ⟩
    exact fn0_function_l kp ((fn0_sat_l z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).mpr
        ((fn0_sat_l zN.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr (fn0_of_function_l kN en'))))
  have inc := (bp_inc_image_l z zN e ei ef en ord (fun x hx => ord.mem (club.1.1 x hx))).mpr inc'
  have HX : M.MemberSubset H X := fun x hx => ja_ordinal_subset_l kpi tc.1 ord lev x (club.1.1 x hx)
  have ind : Mc_indiscernible_d I ω c X A A H := by
    intro a l F r n m p s t ha hn hm hp hs ht si ti
    have no := hw.members_areOrdinals kp n hn
    have oH x (hx : M.mem x H) := ord.mem (club.1.1 x hx)
    have fn {A u f} (h : Fn0_d (M := M) A u f) : Fn0_d (e A) (e u) (e f) :=
      fn0_of_function_l kN (image_function_l e ei ef (fn0_function_l kp h))
    have codeN : Sformula_d K (e ω) (e a) (e l) (e F) (e r) :=
      ⟨image_kpair_l e ef ha.1,(image_sfm_l e ei ef z zN hw hw').mp ha.2.1,em.mpr ha.2.2⟩
    have eval {s} (h : Fn0_d n H s) := image_mc_truth_l z zN e ei ef hw hw' src.1 AX uX hn hm
      (fn0_function_l kp hp) ((fn0_function_l kp h).mono_target_l I HX) ha
    exact (eval hs).trans ((ind' (e a) (e l) (e F) (e r) (e n) (e m) (e p) (e s) (e t) codeN
      (em.mpr hn) (em.mpr hm) (fn hp) (fn hs) (fn ht)
      ((bp_inc_image_l z zN e ei ef (fn0_function_l kp hs) no oH).mp si)
      ((bp_inc_image_l z zN e ei ef (fn0_function_l kp ht) no oH).mp ti)).trans (eval ht).symm)
  obtain_dep ⟨D,bp⟩ := bp_exists_l I z ω c X A A H J
  have copied := (bp_full_image_l z zN e ei ef hw hw' src.1 AX uX ord club.1.1 HX family bp ind en inc
    (ord.transitive ω above)).1
  exact ⟨D,⟨S,X,c,R,J,hw,above,tc,reals,ne,lev,src,
    ⟨C,Q,T,family.codes,family.params,family.labels,family.domain⟩,club,en,inc,bp,ind⟩,
    copied.unique_l K zN.1 bp'⟩

/-- 捕获实际 club 及枚举图后，整个短层证书在传递共同模型内重建。 -/
theorem Cr_sharp_at_d.in_transitive_l {T ω A δ D H g : M.Domain}
    (h : Cr_sharp_at_d z ω A δ D H g) (tr : M.TransitiveSet T)
    {nt : Nonempty {x // M.mem x T}} (zt : (rt_model_l T nt).Models ZF)
    (wt : M.mem ω T) (at₀ : M.mem A T) (dt : M.mem δ T) (ht : M.mem H T) (gt : M.mem g T) :
    ∃ d : (rt_model_l T nt).Domain, d.val = D ∧
      Cr_sharp_at_d zt ⟨ω,wt⟩ ⟨A,at₀⟩ ⟨δ,dt⟩ d ⟨H,ht⟩ ⟨g,gt⟩ := by
  let P := rt_model_l T nt
  let e : P.Domain → M.Domain := Subtype.val
  have ef (a : P.Domain) x : M.mem x (e a) ↔ ∃ y : P.Domain, P.mem y a ∧ e y = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨y,hy,eq⟩ => eq ▸ hy⟩
  let w : P.Domain := ⟨ω,wt⟩
  let a : P.Domain := ⟨A,at₀⟩
  let δ₀ : P.Domain := ⟨δ,dt⟩
  obtain_dep ⟨S,X,c,R,J,hw,above,tc,reals,ne,lev,src,tasks,club,en,inc,bp,ind⟩ := h
  have fn (x : P.Domain) (hx : P.mem x a) : Fn0_d (M := P) w w x := by
    let ρ : Env P 3 := ⟨fun i => [w,w,x].get i,fun _ => w⟩
    exact (fn0_sat_l zt.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((rt_model_delta_l tr nt (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).mpr
        ((fn0_sat_l z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr (reals x.val hx)))
  have ne₀ : ∃ x, P.mem x a := ne.elim fun x hx => ⟨⟨x,tr A at₀ x hx⟩,hx⟩
  obtain_dep ⟨d,cert,eq⟩ := cr_sharp_reflect_l zt z e (fun _ _ h => Subtype.ext h) ef
    (ω := w) (A := a) (δ := δ₀) (H := ⟨H,ht⟩) (g := ⟨g,gt⟩) (rt_omega_l tr nt z.1 w hw) hw above
    (rt_ordinal_l tr nt δ₀ inc.1.1.1) fn ne₀ tc lev src tasks club en inc bp ind
  exact ⟨d,eq,cert⟩

/-- 正则性只在共同传递模型中使用。外层只负责读取已经比较相等的两个实际集合。 -/
theorem cr_sharp_compare_transitive_l {T ω A δ B D H g H' g' : M.Domain}
    (tr : M.TransitiveSet T) {nt : Nonempty {x // M.mem x T}} (zt : (rt_model_l T nt).Models ZF)
    (wt : M.mem ω T) (at₀ : M.mem A T) (dt : M.mem δ T)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP zt)) ⟨δ,dt⟩)
    (left : Cr_sharp_at_d z ω A δ B H g) (right : Cr_sharp_at_d z ω A δ D H' g')
    (ht : M.mem H T) (gt : M.mem g T) (ht' : M.mem H' T) (gt' : M.mem g' T) :
    B = D := by
  obtain_dep ⟨b,bB,bcert⟩ := Cr_sharp_at_d.in_transitive_l z left tr zt wt at₀ dt ht gt
  obtain_dep ⟨d,dD,dcert⟩ := Cr_sharp_at_d.in_transitive_l z right tr zt wt at₀ dt ht' gt'
  have eq := Cr_sharp_club_d.eq_l zt reg ⟨_,_,bcert⟩ ⟨_,_,dcert⟩
  exact bB.symm.trans ((congrArg Subtype.val eq).trans dD)

/-- 源模型可不同。只比较共同环境中实际相同的实数基集及高度，两个原蓝图的像即为同一个集合。 -/
theorem cr_sharp_compare_images_l {P : Structure.{w}} (zN : N.Models ZF) (zP : P.Models ZF)
    (i : M.Domain → P.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, P.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (j : N.Domain → P.Domain) (ji : Function.Injective j)
    (fj : ∀ a y, P.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω A δ D : M.Domain} {ω' A' δ' D' : N.Domain}
    (hw : i ω = j ω') (hA : i A = j A') (hδ : i δ = j δ')
    (reg : P.IsRegularCardinal (kp_pair_l (ZF.modelsKP zP)) (i δ))
    (left : Cr_sharp_club_d z ω A δ D) (right : Cr_sharp_club_d zN ω' A' δ' D') : i D = j D' := by
  have l := Cr_sharp_club_d.image_l z zP i ii fi left
  have r := Cr_sharp_club_d.image_l zN zP j ji fj right
  exact Cr_sharp_club_d.eq_l zP reg l (hw.symm ▸ hA.symm ▸ hδ.symm ▸ r)

/-- 已有低秩任务名池与两侧真实短层时，把地面分离名字在共同模型内求值，再比较两份蓝图。
    所用求值就是原 H 扩张的值，无需 H 对共同模型泛型。 -/
theorem cr_sharp_transport_compare_l {F : Structure.{w}} (zN : N.Models ZF) (zF : F.Models ZF)
    {P R b μ V W σw σA σδ : M.Domain} {G : M.Domain → Prop}
    (order : Cond_order_d M P R b) (gen : Generic_d M P R b G)
    (rank : V_d I μ V) (lim : M.IsLimitOrdinal μ) (pV : M.mem P V) (wV : M.mem W V) (acc : Acc M.mem V)
    (names : ∀ t, M.mem t W → Name_d M P t)
    (i : M.Domain → F.Domain) (ii : Function.Injective i)
    (fi : ∀ a y, F.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    (l : N.Domain → F.Domain) (li : Function.Injective l)
    (fl : ∀ a y, F.mem y (l a) ↔ ∃ x, N.mem x a ∧ l x = y)
    (j : (extension_l M z P R b G).Domain → F.Domain) (ji : Function.Injective j)
    (fj : ∀ a y, F.mem y (j a) ↔ ∃ x, (extension_l M z P R b G).mem x a ∧ j x = y)
    {H T : F.Domain} (hH : F.MemberSubset H (i P)) (hits : ∀ p, G p ↔ F.mem (i p) H)
    (tr : F.TransitiveSet T) (HT : F.mem H T) (fixed : ∀ a, M.mem a V → F.mem (i a) T)
    {nt : Nonempty {x // F.mem x T}} (native : (rt_model_l T nt).Models ZF)
    {ω₀ A₀ δ₀ d₀ H₀ g₀ : N.Domain} {ω A δ d H₁ g₁ : (extension_l M z P R b G).Domain}
    (wv : Qval_d M P R b G σw ω) (av : Qval_d M P R b G σA A) (dv : Qval_d M P R b G σδ δ)
    (hw : l ω₀ = j ω) (hA : l A₀ = j A) (hδ : l δ₀ = j δ)
    (wT : F.mem (l ω₀) T) (aT : F.mem (l A₀) T) (δT : F.mem (l δ₀) T)
    (reg : (rt_model_l T nt).IsRegularCardinal (kp_pair_l (ZF.modelsKP native)) ⟨l δ₀,δT⟩)
    (regH : (extension_l M z P R b G).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l order z gen))) δ)
    (left : Cr_sharp_at_d zN ω₀ A₀ δ₀ d₀ H₀ g₀)
    (right : Cr_sharp_at_d (preserves_zf_l order z gen) ω A δ d H₁ g₁)
    (H₀T : F.mem (l H₀) T) (g₀T : F.mem (l g₀) T) (H₁T : F.mem (j H₁) T) (g₁T : F.mem (j g₁) T)
    (covers : ∀ x, (extension_l M z P R b G).mem x d → ∃ σ, M.mem σ W ∧ Qval_d M P R b G σ x) :
    ∃ τ S, M.mem τ V ∧ M.mem S V ∧ M.mem τ S ∧ Supp_d M P S ∧ Qval_d M P R b G τ d ∧
      F.mem (j d) T ∧ l d₀ = j d := by
  let E := extension_l M z P R b G
  let Z := preserves_zf_l order z gen
  obtain_dep ⟨τ,τN,marks,read⟩ := cr_sharp_name_l z names σw σA σδ
  obtain_dep ⟨B,rect⟩ := ZF.exists_cartesianProduct z I W P
  have τV := v_subset_mem_l I rank (ZF.v_product_mem_l I z rank lim wV pV rect) (fun a ha => by
    obtain_dep ⟨s,p,hs,hp,pair⟩ := marks a ha
    exact (rect a).mpr ⟨s,hs,p,hp,pair⟩)
  obtain ⟨D,τD⟩ := name_value_l (R := R) (z := b) (U := G) τN
  have readD := read order gen wv av dv τD
  have readH := Cr_sharp_club_d.read_l Z ⟨H₁,g₁,right⟩ regH
  have eq : D = d := Z.1.eq_of_same_members D d (fun x => (readD x).trans
    ⟨fun h => (readH x).mp h.2,fun h => ⟨covers x h,(readH x).mpr h⟩⟩)
  have τd := eq ▸ τD
  obtain_dep ⟨S,SV,τS,supp⟩ := np_small_support_l z rank lim τV τN
  obtain_dep ⟨_,_,_,_,_,_,_,mem⟩ := nv_generic_in_transitive_l z zF order gen i ii fi j fj supp τS hits hH tr HT
    (fixed S SV) native (acc.inv τV) τd
  have lcert := Cr_sharp_at_d.image_l zN zF l li fl left
  have rcert := Cr_sharp_at_d.image_l Z zF j ji fj right
  have cmp := cr_sharp_compare_transitive_l zF tr native wT aT δT reg lcert
    (hw.symm ▸ hA.symm ▸ hδ.symm ▸ rcert) H₀T g₀T H₁T g₁T
  exact_pack ⟨τ,S,τV,SV,τS,supp,τd,mem,cmp⟩

end YesMetaZFC.SetTheory.Stationary
