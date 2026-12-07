import YesMetaZFC.SetTheory.Pmax.Condition.ConditionSet
import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityHC

/-! # 同一条件码在共同遗传可数层中的资格 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 只在原成员结构内解释的条件公理，包括原相对构造见证。 -/
private noncomputable def Co_native_condition_d {F : Structure} (v : Fin 4 → F.Domain) : Prop :=
  ∃ k : F.Models KP, Co_zfc_circle_d (kp_pair_l k) (v 1) ∧
    Formula.satisfies (⟨v,fun _ => v 0⟩ : Env F 4) co_native_fields_m

private theorem co_native_condition_image_l (f : N.Domain → M.Domain) (onto : Function.Surjective f)
    (rel : ∀ a b, N.mem a b ↔ M.mem (f a) (f b)) (ext : Extensional M) {v : Fin 4 → N.Domain}
    (h : Co_native_condition_d v) : Co_native_condition_d (fun i => f (v i)) := by
  obtain_dep ⟨k,circle,fields⟩ := h
  let k' := co_native_models_image_l f onto rel ext k
  exact ⟨k',co_circle_image_l f onto rel k k' circle,
    (formula_image_l f onto rel co_native_fields_m (⟨v,fun _ => v 0⟩ : Env N 4)).mp fields⟩

variable (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "Iₙ" => kp_pair_l L

/-- 原条件的数据足以构造原生理论包，包中没有泛型迭代假设。 -/
private theorem co_condition_native_l {ω Ω z p : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p) :
    Co_native_condition_d (fun i : Fin 4 => [P.w,P.k,P.J,P.a].get i) :=
  ⟨P.kpD,P.circle,(co_native_fields_l P.kpD P.w P.k P.J P.a).mpr
    ⟨P.omega,P.height,P.ma,P.ideal,P.normal,P.parameter⟩⟩

omit W in
/-- 用原生公理包、实际计数与独立的迭代性恢复原三元组条件。 -/
private theorem co_condition_of_native_l {ω Ω z p c D R : M.Domain}
    (src : Smem_d I c D R) (tr : M.TransitiveSet D) (count : M.CardinalLessOrEqual I D ω)
    (v : Fin 4 → (smdl_structure_l I (R := R) src.1.2.1).Domain) (w : (v 0).val = ω)
    (tag : Rt_tuple_d (fun i : Fin 3 => [D,(v 2).val,(v 3).val].get i) p)
    (local_ : Co_native_condition_d v) (bound : Id_bounded_d (v 1).val (v 2).val)
    (iter : Co_iterable_d Z ω Ω z c (v 1).val (v 2).val) :
    ∃ q : Co_pmax_condition_d Z ω Ω z p, q.D = D ∧ q.c = c ∧ q.R = R ∧
      q.k.val = (v 1).val ∧ q.J.val = (v 2).val ∧ q.a.val = (v 3).val := by
  obtain_dep ⟨k,circle,fields⟩ := local_
  let E := smdl_structure_l I (R := R) src.1.2.1
  have eq : (fun i : Fin 4 => [v 0,v 1,v 2,v 3].get i) = v :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have sat : Formula.satisfies (⟨fun i : Fin 4 => [v 0,v 1,v 2,v 3].get i,fun _ => v 0⟩ : Env E 4)
      co_native_fields_m := eq.symm ▸ fields
  obtain_dep ⟨ow,height,ma,ideal,normal,param⟩ := (co_native_fields_l k (v 0) (v 1) (v 2) (v 3)).mp sat
  exact_pack ⟨{
    D := D, c := c, R := R, src := src, transitive := tr, count := count, kpD := k,
    w := v 0, k := v 1, J := v 2, a := v 3, omega_eq := w, omega := ow, height := height,
    circle := circle, ma := ma, ideal := ideal, bounded := bound, normal := normal,
    iterable := iter, parameter := param, code := tag },rfl,rfl,rfl,rfl,rfl,rfl⟩

variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
variable (ef : ∀ x y, M.mem y (e x) ↔ ∃ a, N.mem a x ∧ e a = y)
include ei ef

/-- 载体的完整成员关系及固定自然数、临界点、理想、参数随具体包含保持。 -/
private theorem co_native_condition_iff_l {c D R : N.Domain} (src : Smem_d Iₙ c D R)
    (tr : N.TransitiveSet D)
    (v : Fin 4 → (smdl_structure_l Iₙ (R := R) src.1.2.1).Domain) :
    let src' := image_smem_l e ei ef L K src
    let v' : Fin 4 → (smdl_structure_l I (R := e R) src'.1.2.1).Domain :=
      fun i => ⟨e (v i).val,(image_member_l e ei ef).mpr (v i).property⟩
    Co_native_condition_d v ↔ Co_native_condition_d v' := by
  dsimp only
  let src' := image_smem_l e ei ef L K src
  let A := smdl_structure_l Iₙ (R := R) src.1.2.1
  let B := smdl_structure_l I (R := e R) src'.1.2.1
  obtain_dep ⟨f,inj,onto,read,rel⟩ := image_smdl_iso_l e ei ef L K src.1
  let v' : Fin 4 → B.Domain := fun i => ⟨e (v i).val,(image_member_l e ei ef).mpr (v i).property⟩
  change Co_native_condition_d v ↔ Co_native_condition_d v'
  have atPoint : (fun i => f (v i)) = v' := funext fun i => Subtype.ext (read (v i))
  constructor
  · intro h
    exact atPoint ▸ co_native_condition_image_l f onto rel
      (smem_ext_l I src'.1 src'.2 (image_transitive_l e ef tr) Z.1) h
  · intro h
    obtain_dep ⟨g,right⟩ := Classical.axiomOfChoice onto
    have left (a : A.Domain) : g (f a) = a := inj (right (f a))
    have onto' : Function.Surjective g := fun a => ⟨f a,left a⟩
    have rel' (x y : B.Domain) : B.mem x y ↔ A.mem (g x) (g y) := by
      have iff' := (rel (g x) (g y)).symm
      rwa [right x,right y] at iff'
    have eq : (fun i => g (v' i)) = v := funext fun i => by
      rw [← atPoint]
      exact left (v i)
    exact eq ▸ co_native_condition_image_l g onto' rel' (smem_ext_l Iₙ src.1 src.2 tr W.1) h

include W Z in
private theorem co_condition_tag_iff_l {D U a p : N.Domain} :
    Rt_tuple_d (fun i : Fin 3 => [D,U,a].get i) p ↔
    Rt_tuple_d (fun i : Fin 3 => [e D,e U,e a].get i) (e p) := by
  let ρ : Env N 4 := ⟨fun i => [D,U,a,p].get i,fun _ => p⟩
  let t : Fin 3 → Term 4 := fun i => .bound (Fin.castAdd 1 i)
  have inner : (fun i => (t i).eval ρ) = (fun i : Fin 3 => [D,U,a].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have outer : (fun i => (t i).eval (image_env_l e ρ)) = (fun i : Fin 3 => [e D,e U,e a].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have h := (rt_tuple0_sat_l W.1 ρ t (.bound 3)).symm.trans
    ((delta0_image_l e ei ef (rt_tuple0_delta_l t (.bound 3)) ρ).trans
      (rt_tuple0_sat_l Z.1 (image_env_l e ρ) t (.bound 3)))
  change Rt_tuple_d (fun i => (t i).eval ρ) p ↔
    Rt_tuple_d (fun i => (t i).eval (image_env_l e ρ)) (e p) at h
  simpa only [inner,outer] using h

private theorem co_condition_bound_iff_l {κ U : N.Domain} :
    Id_bounded_d κ U ↔ Id_bounded_d (e κ) (e U) := by
  let ρ : Env N 2 := ⟨fun i => [κ,U].get i,fun _ => κ⟩
  exact (id_bounded_sat_l ρ (.bound 0) (.bound 1)).symm.trans
    ((delta0_image_l e ei ef (id_bounded_delta_l ..) ρ).trans (id_bounded_sat_l (image_env_l e ρ) (.bound 0) (.bound 1)))

omit Z in
/-- 用同一原生根包验证迭代性。根的分离与统一化从已核验的原生公理恢复。 -/
private theorem co_condition_pack_iff_l (CM : M.Models ZFC) {ω Ω z c D R : N.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (hΩ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) (e ω))
    (cover : ∀ x, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) x → ∃ a, e a = x)
    (zero : ∀ a, ¬ N.mem a z) (src : Smem_d Iₙ c D R) (tr : N.TransitiveSet D)
    (count : N.CardinalLessOrEqual Iₙ D ω)
    (v : Fin 4 → (smdl_structure_l Iₙ (R := R) src.1.2.1).Domain) :
    let Z₀ := ZFC.models_zf_l CM
    let K₀ := ZF.modelsKP Z₀
    let I₀ := kp_pair_l K₀
    let src' := image_smem_l e ei ef L K₀ src
    let v' : Fin 4 → (smdl_structure_l I₀ (R := e R) src'.1.2.1).Domain :=
      fun i => ⟨e (v i).val,(image_member_l e ei ef).mpr (v i).property⟩
    (Co_native_condition_d v ∧ Co_iterable_d W ω Ω z c (v 1).val (v 2).val) ↔
    (Co_native_condition_d v' ∧ Co_iterable_d Z₀ (e ω) (e Ω) (e z) (e c) (v' 1).val (v' 2).val) := by
  dsimp only
  let Z₀ := ZFC.models_zf_l CM
  let K₀ := ZF.modelsKP Z₀
  let I₀ := kp_pair_l K₀
  let src' := image_smem_l e ei ef L K₀ src
  let B := smdl_structure_l I₀ (R := e R) src'.1.2.1
  let v' : Fin 4 → B.Domain := fun i => ⟨e (v i).val,(image_member_l e ei ef).mpr (v i).property⟩
  have same := co_native_condition_iff_l W Z₀ e ei ef src tr v
  change (Co_native_condition_d v ∧ Co_iterable_d W ω Ω z c (v 1).val (v 2).val) ↔
    (Co_native_condition_d v' ∧ Co_iterable_d Z₀ (e ω) (e Ω) (e z) (e c) (v' 1).val (v' 2).val)
  constructor
  · rintro ⟨native,iter⟩
    have native' : Co_native_condition_d v' := same.mp native
    refine ⟨native',?_⟩
    obtain_dep ⟨k',circle,fields⟩ := native'
    have eq : (fun i : Fin 4 => [v' 0,v' 1,v' 2,v' 3].get i) = v' :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    have sat : Formula.satisfies (⟨fun i : Fin 4 => [v' 0,v' 1,v' 2,v' 3].get i,fun _ => v' 0⟩ : Env B 4)
        co_native_fields_m := eq.symm ▸ fields
    obtain_dep ⟨ow,height,_⟩ := (co_native_fields_l k' (v' 0) (v' 1) (v' 2) (v' 3)).mp sat
    obtain_dep ⟨th,un⟩ := co_condition_theory_l Z₀ wf hw' src' (image_transitive_l e ef tr) k' ow height circle
    obtain_dep ⟨k,_⟩ := native
    exact (co_iterable_absolute_l W CM e ei ef wf hw hw' hΩ cover zero src.1 tr count
      (v 1).property (v 2).property k th un).mp iter
  · rintro ⟨native',iter'⟩
    have native := same.mpr native'
    refine ⟨native,?_⟩
    obtain_dep ⟨k,_⟩ := native
    exact co_iterable_reflect_l W CM e ei ef hw hw' src.1 k iter'

omit W Z ei ef in
private theorem co_native_condition_congr_l {D R B S : M.Domain} {𝒞 : OrderedPairConvention}
    (J₀ : 𝒞.Interpretation M) (ne : ∃ x, M.mem x D) (ne' : ∃ x, M.mem x B)
    {v : Fin 4 → (smdl_structure_l J₀ (R := R) ne).Domain}
    {v' : Fin 4 → (smdl_structure_l J₀ (R := S) ne').Domain}
    (d : D = B) (r : R = S) (agree : ∀ i, (v i).val = (v' i).val)
    (h : Co_native_condition_d v) : Co_native_condition_d v' := by
  subst B S
  have eq : v = v' := funext fun i => Subtype.ext (agree i)
  exact eq ▸ h

omit Z in
/-- 原条件码的资格双向绝对。向内以共同 HC 回收原载体、原成员图和实际计数单射。 -/
theorem co_condition_absolute_l (CM : M.Models ZFC) {ω Ω z p : N.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (hΩ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) (e ω))
    (cover : ∀ x, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) x → ∃ a, e a = x)
    (zero : ∀ a, ¬ N.mem a z) :
    Nonempty (Co_pmax_condition_d W ω Ω z p) ↔
      Nonempty (Co_pmax_condition_d (ZFC.models_zf_l CM) (e ω) (e Ω) (e z) (e p)) := by
  let Z₀ := ZFC.models_zf_l CM
  let K₀ := ZF.modelsKP Z₀
  let I₀ := kp_pair_l K₀
  have mem {a b : N.Domain} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  constructor
  · rintro ⟨P⟩
    let src' := image_smem_l e ei ef L K₀ P.src
    let A := smdl_structure_l Iₙ (R := P.R) P.src.1.2.1
    let B := smdl_structure_l I₀ (R := e P.R) src'.1.2.1
    let v : Fin 4 → A.Domain := fun i => [P.w,P.k,P.J,P.a].get i
    let v' : Fin 4 → B.Domain := fun i => ⟨e (v i).val,mem.mpr (v i).property⟩
    obtain_dep ⟨native,iter⟩ := (co_condition_pack_iff_l W e ei ef CM wf hw hw' hΩ cover zero P.src P.transitive P.count v).mp
      ⟨co_condition_native_l W P,P.iterable⟩
    obtain_dep ⟨f,num⟩ := P.count
    have count : M.CardinalLessOrEqual I₀ (e P.D) (e ω) :=
      ⟨e f,image_injection_l (hEN := Z₀.1) (hPN := KP.exists_pair K₀) e ei ef num⟩
    obtain_dep ⟨Q,_⟩ := co_condition_of_native_l Z₀ src' (image_transitive_l e ef P.transitive) count v'
      (congrArg e P.omega_eq) ((co_condition_tag_iff_l W Z₀ e ei ef).mp P.code) native
      ((co_condition_bound_iff_l e ei ef).mp P.bounded) iter
    exact ⟨Q⟩
  · rintro ⟨P⟩
    obtain ⟨j,idω⟩ := ZF.exists_identityBijection Z₀ I₀ (e ω)
    have wΩ := (hΩ.2 (e ω) (hw'.isOrdinal K₀)).mpr ⟨j,idω.1⟩
    have reg := ZFC.hartogs_regular_l I₀ CM hw' ⟨ZF.omega_cardinal_l I₀ Z₀ hw',j,idω.1⟩ hΩ
    obtain_dep ⟨HC,hc⟩ := ZF.h_exists_l I₀ Z₀ reg.isCardinal
    have DH := (hc P.D).mpr (ZF.hmem_of_subset_l I₀ Z₀ reg.isLimitOrdinal P.transitive (fun _ h => h) wΩ P.count)
    have RH := ZFC.h_relation_l CM hw' reg wΩ hc DH DH (R := P.R) (fun t ht => by
      obtain_dep ⟨x,y,xy⟩ := P.src.1.2.2.1 t ht
      obtain_dep ⟨hx,hy,_⟩ := (P.src.2 x y).mp ⟨t,xy,ht⟩
      exact ⟨x,hx,y,hy,xy⟩)
    have cH := ZFC.h_kpair_l CM hw' reg wΩ hc P.src.1.1 DH RH
    obtain_dep ⟨D,dD⟩ := cover P.D ((hc _).mp DH)
    obtain_dep ⟨R,rR⟩ := cover P.R ((hc _).mp RH)
    obtain_dep ⟨c,cc⟩ := cover P.c ((hc _).mp cH)
    have member {x} (hx : M.mem x P.D) : M.mem x (e D) := by rw [dD]; exact hx
    obtain_dep ⟨κ,kD,kk⟩ := (ef D P.k.val).mp (member P.k.property)
    obtain_dep ⟨U,uD,uU⟩ := (ef D P.J.val).mp (member P.J.property)
    obtain_dep ⟨a,aD,aa⟩ := (ef D P.a.val).mp (member P.a.property)
    have owD : M.mem (e ω) P.D := Eq.mp (congrArg (fun x => M.mem x P.D) P.omega_eq) P.w.property
    have wD : N.mem ω D := mem.mp (member owD)
    obtain_dep ⟨f,num⟩ := P.count
    have wH := ZF.h_ordinal_l I₀ Z₀ reg.isLimitOrdinal hc wΩ
    have fH := ZFC.h_function_l CM hw' reg wΩ hc DH
      (num.1.mono_target_l I₀ (ZF.h_transitive_l I₀ Z₀ hc (e ω) wH))
    obtain_dep ⟨g,gf⟩ := cover f ((hc _).mp fH)
    let ρ : Env N 3 := ⟨fun i => [D,ω,g].get i,fun _ => ω⟩
    have outInj : Co_inj0_d (e D) (e ω) (e g) := by
      rw [dD,gf]
      exact (co_inj0_iff_l K₀).mpr num
    have inInj := (co_inj0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (co_inj0_delta_l ..) ρ).mpr
        ((co_inj0_sat_l Z₀.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr outInj))
    have count : N.CardinalLessOrEqual Iₙ D ω := ⟨g,(co_inj0_iff_l L).mp inInj⟩
    let σ : Env N 3 := ⟨fun i => [c,D,R].get i,fun _ => c⟩
    have outChart : Co_member0_d (e c) (e D) (e R) := by
      rw [cc,dD,rR]
      exact (co_member0_iff_l K₀).mpr ⟨P.transitive,P.src⟩
    have inChart := (co_member0_sat_l W.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (co_member0_delta_l ..) σ).mpr
        ((co_member0_sat_l Z₀.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)).mpr outChart))
    obtain_dep ⟨tr,src⟩ := (co_member0_iff_l L).mp inChart
    let A := smdl_structure_l Iₙ (R := R) src.1.2.1
    let v : Fin 4 → A.Domain := fun i => [⟨ω,wD⟩,⟨κ,kD⟩,⟨U,uD⟩,⟨a,aD⟩].get i
    let src' := image_smem_l e ei ef L K₀ src
    let B := smdl_structure_l I₀ (R := e R) src'.1.2.1
    let v' : Fin 4 → B.Domain := fun i => ⟨e (v i).val,mem.mpr (v i).property⟩
    have eq : ∀ i : Fin 4, ([P.w,P.k,P.J,P.a].get i).val = (v' i).val :=
      Fin.cases P.omega_eq (Fin.cases kk.symm (Fin.cases uU.symm (Fin.cases aa.symm (fun i => i.elim0))))
    have native' : Co_native_condition_d v' := co_native_condition_congr_l I₀ P.src.1.2.1 src'.1.2.1
      dD.symm rR.symm eq (co_condition_native_l Z₀ P)
    have iter' : Co_iterable_d Z₀ (e ω) (e Ω) (e z) (e c) (e κ) (e U) := by
      rw [cc,kk,uU]
      exact P.iterable
    obtain_dep ⟨native,iter⟩ := (co_condition_pack_iff_l W e ei ef CM wf hw hw' hΩ cover zero src tr count v).mpr
      ⟨native',iter'⟩
    have tag : Rt_tuple_d (fun i : Fin 3 => [e D,e U,e a].get i) (e p) := by
      rw [dD,uU,aa]
      exact P.code
    have bound : Id_bounded_d (e κ) (e U) := by
      rw [kk,uU]
      exact P.bounded
    obtain_dep ⟨Q,_⟩ := co_condition_of_native_l W src tr count v rfl
      ((co_condition_tag_iff_l W Z₀ e ei ef).mpr tag) native ((co_condition_bound_iff_l e ei ef).mpr bound) iter
    exact ⟨Q⟩

omit W Z in
/-- 若实际 HC 保持可迭代性句子，原条件在有新增实数的背景中仍是同一载体的条件。
    目标的第一不可数序数由目标自己计算。 -/
theorem co_condition_hc_image_l (CN : N.Models ZFC) (CM : M.Models ZFC)
    {ω Ω z p A : N.Domain} {Ω' A' : M.Domain}
    (wf : WellFounded N.mem) (wf' : WellFounded M.mem)
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω))
    (hΩ : N.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))) Ω ω)
    (hΩ' : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Ω' (e ω))
    (zero : ∀ a, ¬ N.mem a z) (P : Co_pmax_condition_d (ZFC.models_zf_l CN) ω Ω z p)
    (truth : ∀ v : Fin 7 → N.Domain, (∀ i, Kh_counted_d ω (v i)) →
      (Kh_truth_d A (Kh_counted_d ω) co_iterable_hc_m v ↔
        Kh_truth_d A' (Kh_counted_d (e ω)) co_iterable_hc_m (e ∘ v))) :
    ∃ Q : Co_pmax_condition_d (ZFC.models_zf_l CM) (e ω) Ω' (e z) (e p),
      Q.D = e P.D ∧ Q.c = e P.c ∧ Q.R = e P.R ∧ Q.k.val = e P.k.val ∧
        Q.J.val = e P.J.val ∧ Q.a.val = e P.a.val := by
  let ZN := ZFC.models_zf_l CN
  let ZM := ZFC.models_zf_l CM
  let KN := ZF.modelsKP ZN
  let KM := ZF.modelsKP ZM
  let JN := kp_pair_l KN
  let JM := kp_pair_l KM
  have em {a b : N.Domain} := image_member_l e ei ef (a := a) (b := b)
  let src' := image_smem_l e ei ef KN KM P.src
  let F := smdl_structure_l JM (R := e P.R) src'.1.2.1
  let v : Fin 4 → (smdl_structure_l JN (R := P.R) P.src.1.2.1).Domain := fun i => [P.w,P.k,P.J,P.a].get i
  let v' : Fin 4 → F.Domain := fun i => ⟨e (v i).val,em.mpr (v i).property⟩
  have tr' := image_transitive_l e ef P.transitive
  have native := (co_native_condition_iff_l ZN ZM e ei ef P.src P.transitive v).mp (co_condition_native_l ZN P)
  obtain_dep ⟨f,fi⟩ := P.count
  have count' : M.CardinalLessOrEqual JM (e P.D) (e ω) := ⟨e f,image_injection_l
    (hEN := ZM.1) (hPN := KP.exists_pair KM) e ei ef fi⟩
  have zero' x : ¬ M.mem x (e z) := fun h => (ef z x).mp h |>.elim fun a ha => zero a ha.1
  obtain_dep ⟨H,hH⟩ := KP.kprod_exists_l KN ω ω
  obtain_dep ⟨T,hT⟩ := KP.kprod_exists_l KN ω H
  obtain_dep ⟨C,hC⟩ := scode_exists_l JN ZN hw
  have move {a b c : N.Domain} (h : N.IsCartesianProduct JN a b c) :=
    image_product_l (hEN := ZM.1) (hPN := KP.exists_pair KM) e ei ef h
  obtain_dep ⟨th,un⟩ := co_condition_theory_l ZN wf hw P.src P.transitive P.kpD P.omega P.height P.circle
  obtain_dep ⟨own,old⟩ := co_iterable_hc_truth_l CN (A := A) wf hw hΩ zero P.src P.transitive
    P.count P.k.property P.J.property P.kpD th un hH hT hC
  have iter : Co_iterable_d ZM (e ω) Ω' (e z) (e P.c) (e P.k.val) (e P.J.val) := by
    obtain_dep ⟨k,circle,fields⟩ := native
    have slots : (fun i : Fin 4 => [v' 0,v' 1,v' 2,v' 3].get i) = v' :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    obtain_dep ⟨ow,height,_⟩ := (co_native_fields_l k (v' 0) (v' 1) (v' 2) (v' 3)).mp
      (slots.symm ▸ fields)
    obtain_dep ⟨th',un'⟩ := co_condition_theory_l ZM wf' hw' src' tr' k ow height circle
    obtain_dep ⟨_,ext⟩ := co_iterable_hc_truth_l CM (A := A') wf' hw' hΩ' zero' src' tr' count'
      (v' 1).property (v' 2).property k th' un' (move hH) (move hT)
      (Internal.image_scode_l e ei ef ZN ZM hw hw' hC)
    apply ext.mp
    have eq : (e ∘ fun i : Fin 7 => [ω,T,C,z,P.k.val,P.J.val,P.c].get i) =
        (fun i : Fin 7 => [e ω,e T,e C,e z,e P.k.val,e P.J.val,e P.c].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))
    exact eq ▸ (truth _ own).mp (old.mpr P.iterable)
  exact co_condition_of_native_l ZM src' tr' count' v'
    (congrArg e P.omega_eq) ((co_condition_tag_iff_l ZN ZM e ei ef).mp P.code) native
    ((co_condition_bound_iff_l e ei ef).mp P.bounded) iter

end YesMetaZFC.SetTheory.Pmax
