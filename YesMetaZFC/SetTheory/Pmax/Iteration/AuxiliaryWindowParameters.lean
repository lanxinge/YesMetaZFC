import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryArchiveGround
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryGroundImage
import YesMetaZFC.SetTheory.HereditaryWeak
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
import YesMetaZFC.Model.SetTheory.Reflection.SourceTransfer
import YesMetaZFC.Model.Forcing.Names.Enumeration

section _merged_0_AuxiliaryBadWindow
/-! # 原地面公式和同一辅助扩张中的实际坏窗口 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u v
variable {M N : Structure.{u}}

/-- 十个原值依次为 ω、指令域、公式码、阶段域、零、临界参数、理想、末阶段、
    窗口的根值、根模型码。 -/
noncomputable def il_window_fixed_m : List (Fin 22 × Fin 10) :=
  il_archive_window_slots_m 0 1 2 3 4 5 6 7 8 9

private noncomputable def Il_aux_window_result_d {F : Structure.{v}} (Z : F.Models ZF) (b : Fin 10 → F.Domain)
    (P : F.Domain) (good ground : Prop) : Prop :=
  let I := kp_pair_l (ZF.modelsKP Z)
  ∀ (X R : F.Domain) (src : Smdl_d I (b 9) X R),
    F.mem (b 5) X → F.mem (b 6) X → (smdl_structure_l I (R := R) src.2.1).Models KP →
    Sc_theory_d I (b 0) X R → Sc_uniform_d I (b 0) X R (b 5) →
    F.IsCartesianProduct I (b 1) (b 0) P → Scode_d I (b 0) (b 2) →
    let bad : Prop := Il_bad_window_d Z (b 0) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)
    (good ↔ bad) ∧ (bad → ground)

/-- 一个符合预算公式的非零条件被真实泛型接受，当且仅当在该扩张中
    同一个固定根码、长度和根窗口存在实际坏历史。 -/
theorem il_aux_bad_window_l (kp : M.Models KP) (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) H ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) H ν A)
    (wf : WellFounded M.mem) (wn : WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (a : Fin 10 → M.Domain) (hw : M.IsOmega (a 0)) (s : Fin 8 → M.Domain) (frame : Il_ground_frame_d 0 a s)
    {G : N.Domain → Prop} (g : Generic_d N (j (s 6)) (j (s 7)) (j (s 6)) G) :
    let kn := ZF.modelsKP (ZFC.models_zf_l zc)
    let F := ext_structure_l (il_weak_names_l kn wn (j (s 6))) G
    ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC),
      (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
      (∀ x y, F.mem y (f x) ↔ ∃ t, M.mem t x ∧ f t = y) ∧
      Il_aux_window_result_d (ZFC.models_zf_l zfc) (f ∘ a) (f (s 1))
        (∃ q, G (j q) ∧ Check_forces_at_d (s 6) (s 7) (s 6) q
          (il_frame_test_m 0 il_window_fixed_m) (il_frame_values_m a s))
        (Formula.satisfies ⟨a,fun _ => a 0⟩ (il_bad_ground_m 0 il_window_fixed_m .bound)) := by
  obtain_dep ⟨f,zfc,V,U,W,E,S,e,D,T,k,fmap,fi,full,ωF,prod,lim,rV,aV,_,νμ,lim',rU,μθ,lim'',rW,_,
    ew,ord,dw,ref,eq,_⟩ := il_aux_ground_budget_l kp zc sep power enum wf wn j ji jf 0 il_window_fixed_m a hw s frame g
  refine_pack ⟨f,zfc,fmap,fi,full,?_⟩
  intro X R src κX JX kX th un ops codes
  let F := ext_structure_l (il_weak_names_l (ZF.modelsKP (ZFC.models_zf_l zc)) wn (j (s 6))) G
  let b := f ∘ a
  let wanted := il_archive_window_slots_m (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)
  have fixed q (hq : q ∈ wanted) : F.mem q.2 (f (s 0)) := by
    change q ∈ il_window_fixed_m.map (fun p => (p.1,f (a p.2))) at hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact (image_member_l f fi full).mpr (frame.2.2.2 p.2)
  have exact_window : Il_param_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfc)))
      (b 0) (f (s 1)) (f (s 4)) (f (s 0)) wanted ↔
      Il_bad_window_d (ZFC.models_zf_l zfc) (b 0) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) := by
    exact il_bad_window_archive_iff_l zfc ωF src κX JX kX th un prod ops codes
      lim rV aV νμ lim' rU μθ lim'' rW ew ord dw ref fixed
  have compare := eq.trans exact_window
  refine ⟨compare,fun bad => ?_⟩
  obtain_dep ⟨q,_,hq⟩ := compare.mpr bad
  exact (il_bad_ground_sat_l kp ⟨a,fun _ => a 0⟩ 0 il_window_fixed_m .bound).mpr ⟨s,frame,q,hq⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AuxiliaryBadWindow

section _merged_1_AuxiliaryWindowParameters
/-! # 由原三元组及理想核验坏档案的固定槽位 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

/-- KP 中直接构造非空实际集合的隶属关系码。 -/
theorem il_smem_exists_l {H : M.Domain} (nonempty : ∃ x, M.mem x H) :
    ∃ c R, Smem_d I c H R := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => H⟩
  let φ : Delta0BinarySchema 0 := {
    code := .mem 1 0
    delta0 := .mem .. }
  obtain_dep ⟨R,r⟩ := rw_rel_exists_l kp φ ρ H
  have rel x y : Rd_entry_d x y R ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y := r.entry_l kp
  obtain_dep ⟨c,pair⟩ := (I).total H R
  refine ⟨c,R,⟨pair,nonempty,?_,fun x y h => ⟨((rel x y).mp h).1,((rel x y).mp h).2.1⟩⟩,rel⟩
  intro p hp
  obtain_dep ⟨x,_,y,_,pair,_⟩ := (r p).mp hp
  exact ⟨x,y,pair⟩

omit kp in
theorem il_ideal_union_l {κ J : M.Domain} (base : Id_base_d κ J) (points : Id_nonprincipal_d κ J) :
    M.IsUnionOf κ J := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨A,aJ,read⟩ := points x hx
    exact ⟨A,aJ,(read x).mpr rfl⟩
  · rintro ⟨A,aJ,hx⟩
    exact base.1 A aJ x hx

/-- 行的十个坐标依次为自然数域、指令域、公式码、阶段域、零、理想载体、
    数字平方、遗传片段、隶属图、根模型码。 -/
set_predicate Il_window_seed_d / il_window_seed_m (γ χ η J v:10) in M using I, kp, kp.1 :=
  ⟪KP.ord0_sat_l(γ) ∧ Formula.satisfies_isRegularCardinal_iff(χ) ∧
    v[0] ∈ χ ∧ v[5] ∈ χ ∧ η ∈ χ ∧
    Formula.satisfies_isOmega_iff(v[0]) ∧ (∀ t ∈ v[4] , ⊥) ∧ KP.succ0_sat_l(v[3] ,γ) ∧
    KP.ord0_sat_l(v[5]) ∧ Formula.satisfies_isUnion_iff(v[5] ,J) ∧
    Formula.satisfies_isCartesianProduct_iff(v[6] ,v[0] ,v[0]) ∧
    Formula.satisfies_isCartesianProduct_iff(v[1] ,v[0] ,v[6]) ∧ Scode_d(v[0] ,v[2]) ∧
    H_d(χ,v[7]) ∧ Formula.satisfies_isTransitive_iff(v[7]) ∧
    v[5] ∈ v[7] ∧ J ∈ v[7] ∧ η ∈ v[7] ∧ Smem_d(v[9] ,v[7] ,v[8]) ∧
    ∃ P, Il_budget_d(v[5] ,v[7] ,P)⟫

/-- 在辅助力迫之前实际构造规范种子。遗传根使用共同预算给定的实际集合，
    理想的非主性使临界载体可由原理想唯一回收。 -/
theorem il_window_seed_exists_l (sep : Sep_schema_d M)
    (power : ∀ A, ∃ B, M.IsPowerSetOf B A) {ω γ χ η κ J H : M.Domain}
    (hw : M.IsOmega ω) (oγ : M.IsOrdinal γ) (rχ : M.IsRegularCardinal I χ)
    (wχ : M.mem ω χ) (kχ : M.mem κ χ) (eχ : M.mem η χ)
    (base : Id_base_d κ J) (points : Id_nonprincipal_d κ J) (hH : H_d I χ H) (jh : M.mem J H)
    (budget : ∃ P, Il_budget_d κ H P) :
    ∃ v, Il_window_seed_d kp γ χ η J v := by
  have lim := rχ.isLimitOrdinal
  have kh := kp_h_ordinal_l kp sep lim hH kχ
  have eh := kp_h_ordinal_l kp sep lim hH eχ
  obtain_dep ⟨c,R,root⟩ := il_smem_exists_l kp ⟨κ,kh⟩
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω ω
  obtain_dep ⟨L,hL⟩ := KP.kprod_exists_l kp ω P
  obtain_dep ⟨C,hC⟩ := scode_exists_of_l I kp sep power (KP.kprod_exists_l kp) hw
  obtain_dep ⟨α,_,aγ⟩ := KP.ordinal_successor_l kp oγ
  obtain_dep ⟨z,zero,_⟩ := hw.1.1
  let v : Fin 10 → M.Domain := fun i => [ω,L,C,α,z,κ,P,H,R,c].get i
  exact_pack ⟨v,oγ,rχ,wχ,kχ,eχ,hw,zero,aγ,lim.1.mem kχ,il_ideal_union_l base points,hP,hL,hC,
    hH,kp_h_transitive_l kp sep hH,kh,jh,eh,root,budget⟩

/-- 同一原三元组及理想所确定的语法资料和遗传根码逐槽相等。 -/
theorem il_window_seed_unique_l {γ χ η J : M.Domain} {v w : Fin 10 → M.Domain}
    (h : Il_window_seed_d kp γ χ η J v) (g : Il_window_seed_d kp γ χ η J w) : v = w := by
  obtain_dep ⟨_,_,_,_,_,ov,zv,av,_,kv,pv,lv,cv,hv,_,_,_,_,rv,_⟩ := h
  obtain_dep ⟨_,_,_,_,_,ow,zw,aw,_,kw,pw,lw,cw,hw,_,_,_,_,rw,_⟩ := g
  have e₀ : v 0 = w 0 := kp.1.eq_of_same_members _ _ fun t => ⟨ov.2 _ ow.1 t,ow.2 _ ov.1 t⟩
  have e₄ : v 4 = w 4 := kp.1.eq_of_same_members _ _ fun t => iff_of_false (zv t) (zw t)
  have e₃ : v 3 = w 3 := Structure.SuccessorOf.eq kp.1 av aw
  have e₅ : v 5 = w 5 := Structure.IsUnionOf.eq kp.1 kv kw
  have e₆ : v 6 = w 6 := kp.1.eq_of_same_members _ _ fun t =>
    (pv t).trans ((show M.IsCartesianProduct I (w 6) (v 0) (v 0) from e₀.symm ▸ pw) t).symm
  have e₁ : v 1 = w 1 := kp.1.eq_of_same_members _ _ fun t =>
    (lv t).trans ((show M.IsCartesianProduct I (w 1) (v 0) (v 6) from e₀.symm ▸ e₆.symm ▸ lw) t).symm
  have e₂ : v 2 = w 2 := scode_unique_l I kp.1 cv (e₀.symm ▸ cw)
  have e₇ : v 7 = w 7 := h_unique_l I kp.1 hv hw
  have ⟨e₉,e₈⟩ := smem_unique_l I kp.1 rv (show Smem_d I (w 9) (v 7) (w 8) from e₇.symm ▸ rw)
  funext i
  exact Fin.cases e₀ (Fin.cases e₁ (Fin.cases e₂ (Fin.cases e₃ (Fin.cases e₄
    (Fin.cases e₅ (Fin.cases e₆ (Fin.cases e₇ (Fin.cases e₈ (Fin.cases e₉ (fun j => Fin.elim0 j)))))))))) i

/-- 缩短阶段长或窗口界时，只需重建阶段长的实际后继。
    遗传根和其余原种子坐标继续使用原值。 -/
theorem il_window_seed_shrink_l {γ χ η J δ ζ : M.Domain} {s : Fin 10 → M.Domain}
    (seed : Il_window_seed_d kp γ χ η J s) (short : δ = γ ∨ M.mem δ γ)
    (low : ζ = η ∨ M.mem ζ η) :
    ∃ t, Il_window_seed_d kp δ χ ζ J t ∧ ∀ i, i ≠ 3 → t i = s i := by
  obtain_dep ⟨og,rc,wc,kc,ec,hw,hz,_,ok,un,prod,ops,codes,hh,tr,kh,jh,eh,sr,bd⟩ := seed
  have od : M.IsOrdinal δ := short.elim (fun eq => eq.symm ▸ og) og.mem
  have lc : M.mem ζ χ := low.elim (fun eq => eq.symm ▸ ec) (rc.1.1.transitive η ec ζ)
  have lh : M.mem ζ (s 7) := low.elim (fun eq => eq.symm ▸ eh) (tr η eh ζ)
  obtain_dep ⟨α,_,succ⟩ := KP.ordinal_successor_l kp od
  let t (i : Fin 10) : M.Domain := if i = 3 then α else s i
  refine ⟨t,?_,fun i hi => ite_eq_right hi⟩
  simpa [Il_window_seed_d,t] using
    (show M.IsOrdinal δ ∧ M.IsRegularCardinal I χ ∧ M.mem (s 0) χ ∧ M.mem (s 5) χ ∧ M.mem ζ χ ∧
      M.IsOmega (s 0) ∧ (∀ x, ¬ M.mem x (s 4)) ∧ M.SuccessorOf α δ ∧ M.IsOrdinal (s 5) ∧
      M.IsUnionOf (s 5) J ∧ M.IsCartesianProduct I (s 6) (s 0) (s 0) ∧
      M.IsCartesianProduct I (s 1) (s 0) (s 6) ∧ Scode_d I (s 0) (s 2) ∧ H_d I χ (s 7) ∧
      M.TransitiveSet (s 7) ∧ M.mem (s 5) (s 7) ∧ M.mem J (s 7) ∧ M.mem ζ (s 7) ∧ Smem_d I (s 9) (s 7) (s 8) ∧
        (∃ P, Il_budget_d (s 5) (s 7) P) from
      ⟨od,rc,wc,kc,lc,hw,hz,succ,ok,un,prod,ops,codes,hh,tr,kh,jh,lh,sr,bd⟩)

/-- 辅助扩张使用旧遗传片段的检查像及其原隶属图。
    数字语法表在扩张中仍完整，阶段域的后继方程和三个根成员也逐项保持。 -/
theorem il_window_seed_image_l {N : Structure.{v}} (Z : N.Models ZF)
    (power : ∀ A, ∃ B, M.IsPowerSetOf B A) (wf : WellFounded M.mem)
    (f : M.Domain → N.Domain) (fi : Function.Injective f)
    (full : ∀ x y, N.mem y (f x) ↔ ∃ a, M.mem a x ∧ f a = y)
    {γ χ η J : M.Domain} {s : Fin 10 → M.Domain} (seed : Il_window_seed_d kp γ χ η J s) :
    let K := kp_pair_l (ZF.modelsKP Z)
    N.IsOmega (f (s 0)) ∧ N.IsCartesianProduct K (f (s 6)) (f (s 0)) (f (s 0)) ∧
    N.IsCartesianProduct K (f (s 1)) (f (s 0)) (f (s 6)) ∧ Scode_d K (f (s 0)) (f (s 2)) ∧
    N.SuccessorOf (f (s 3)) (f γ) ∧ (∀ x, ¬ N.mem x (f (s 4))) ∧
    Smem_d K (f (s 9)) (f (s 7)) (f (s 8)) ∧ N.TransitiveSet (f (s 7)) ∧
    N.mem (f (s 5)) (f (s 7)) ∧ N.mem (f J) (f (s 7)) ∧ N.mem (f η) (f (s 7)) := by
  obtain_dep ⟨_,_,_,_,_,hw,hz,hα,_,_,prod,ops,codes,_,tr,kh,jh,eh,root,_⟩ := seed
  let kn := ZF.modelsKP Z
  have hw' := il_aux_omega_image_l kp wf Z.1 f fi full hw
  have product {P A B : M.Domain} (h : M.IsCartesianProduct I P A B) :
      N.IsCartesianProduct (kp_pair_l kn) (f P) (f A) (f B) :=
    image_product_l (hEN := Z.1) (hPN := KP.exists_pair kn) f fi full h
  have empty x (hx : N.mem x (f (s 4))) : False := by
    obtain_dep ⟨y,hy,_⟩ := (full (s 4) x).mp hx
    exact hz y hy
  have member {a b : M.Domain} (h : M.mem a b) := (image_member_l f fi full).mpr h
  exact_pack ⟨hw',product prod,product ops,image_scode_kp_l kp Z f fi full power hw hw' codes,
    image_successor_l (hEN := Z.1) f fi full kp.1 hα,empty,
    image_smem_l f fi full kp kn root,image_transitive_l f full tr,member kh,member jh,member eh⟩

/-- 原档案中的十个实参由同一个规范种子读出。 -/
noncomputable def il_window_args_m {A : Type v} (γ η J : A) (v : Fin 10 → A) : Fin 10 → A :=
  fun i => [v 0,v 1,v 2,v 3,v 4,v 5,J,γ,η,v 9].get i

private noncomputable def il_seed_coord_m {d} (i : Fin 10) : Term (d+10) :=
  .bound ⟨i.val,by omega⟩

/-- 四个原参数的一阶坏历史候选式。
    根载体、语法资料、阶段图索引和辅助力迫都由原条件核验。 -/
noncomputable def il_bad_original_m {d} (γ χ η J : Term d) : Formula 1 d :=
  let v := il_seed_coord_m (d := d)
  let g := rt_lift_m 10 γ
  let x := rt_lift_m 10 χ
  let a := rt_lift_m 10 η
  let j := rt_lift_m 10 J
  rt_exists_m 10 (.conj (il_window_seed_m g x a j v)
    (il_bad_ground_m 0 il_window_fixed_m (il_window_args_m g a j v)))

set_option maxRecDepth 4096 in
theorem il_bad_original_m_freeClosed {d} (γ χ η J : Term d)
    (hg : γ.freeSupport = []) (hx : χ.freeSupport = [])
    (ha : η.freeSupport = []) (hj : J.freeSupport = []) : (il_bad_original_m γ χ η J).FreeClosed := by
  have lift (t : Term d) (h : t.freeSupport = []) : (rt_lift_m 10 t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  apply (rt_exists_closed_l _).mpr
  refine ⟨il_window_seed_m_freeClosed _ _ _ _ _ (lift γ hg) (lift χ hx) (lift η ha) (lift J hj) (fun _ => rfl),?_⟩
  apply il_bad_ground_closed_l
  intro i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases (lift J hj) (Fin.cases (lift γ hg) (Fin.cases (lift η ha)
      (Fin.cases rfl (fun j => Fin.elim0 j)))))))))) i

/-- 使用本行实际遗传根及规范资料的坏历史地面见证。 -/
noncomputable def Il_original_bad_d (γ χ η J : M.Domain) : Prop :=
  ∃ v : Fin 10 → M.Domain, Il_window_seed_d kp γ χ η J v ∧
    let a := il_window_args_m γ η J v
    ∃ s : Fin 8 → M.Domain, Il_ground_frame_d 0 a s ∧
      Some_check_forces_d (s 6) (s 7) (s 6) (il_frame_test_m 0 il_window_fixed_m) (il_frame_values_m a s)

set_option maxRecDepth 4096 in
/-- 四参数正文精确存在同一规范种子及其地面见证。 -/
theorem il_bad_original_sat_l {d} (ρ : Env M d) (γ χ η J : Term d) :
    Formula.satisfies ρ (il_bad_original_m γ χ η J) ↔
      Il_original_bad_d kp (γ.eval ρ) (χ.eval ρ) (η.eval ρ) (J.eval ρ) := by
  rw [il_bad_original_m,rt_exists_sat_l,Il_original_bad_d]
  apply exists_congr
  intro v
  have value (i : Fin 10) : (il_seed_coord_m i).eval (rt_push_d ρ 10 v) = v i :=
    rt_push_new_l ρ v i
  have arguments : (fun i => (il_window_args_m (rt_lift_m 10 γ) (rt_lift_m 10 η) (rt_lift_m 10 J)
      il_seed_coord_m i).eval (rt_push_d ρ 10 v)) =
      il_window_args_m (γ.eval ρ) (η.eval ρ) (J.eval ρ) v := by
    funext i
    exact Fin.cases (value 0) (Fin.cases (value 1) (Fin.cases (value 2) (Fin.cases (value 3)
      (Fin.cases (value 4) (Fin.cases (value 5) (Fin.cases (rt_lift_eval_l ρ v J)
        (Fin.cases (rt_lift_eval_l ρ v γ) (Fin.cases (rt_lift_eval_l ρ v η)
          (Fin.cases (value 9) (fun j => Fin.elim0 j)))))))))) i
  simp only [Formula.satisfies_conj_iff,il_window_seed_sat_l kp,il_bad_ground_sat_l kp,rt_lift_eval_l,value,arguments]

private noncomputable def Il_original_window_result_d {F : Structure.{v}} (Z : F.Models ZF) (w : Fin 10 → F.Domain)
    (γ η J : F.Domain) (good ground old : Prop) : Prop :=
  let K := kp_pair_l (ZF.modelsKP Z)
  let bad := Il_bad_window_d Z (w 0) (w 3) (w 4) (w 5) J γ η (w 9)
  ∃ src : Smem_d K (w 9) (w 7) (w 8),
    (smdl_structure_l K (R := w 8) src.1.2.1).Models KP ∧
    Sc_theory_d K (w 0) (w 7) (w 8) ∧ Sc_uniform_d K (w 0) (w 7) (w 8) (w 5) ∧
    (good ↔ bad) ∧ (bad → ground) ∧ (old → ground)

/-- 对母背景中已验证闭性的根，实际辅助泛型读取同一检查像。
    源的 KP、全内部分离、统一化及语法表同时保持。 -/
theorem il_aux_original_bad_l {N : Structure.{u}} (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo I H ν A ∧ M.IsSetSurjectiveOnto I H ν A)
    (wf : WellFounded M.mem) (wn : WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {γ χ η J : M.Domain} {s : Fin 10 → M.Domain} (seed : Il_window_seed_d kp γ χ η J s)
    (src : Smem_d I (s 9) (s 7) (s 8))
    (kH : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (R := j (s 8))
      (image_smem_l j ji jf kp (ZF.modelsKP (ZFC.models_zf_l zc)) src).1.2.1).Models KP)
    (th : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)))
    (un : Sc_uniform_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)) (j (s 5)))
    (v : Fin 8 → M.Domain) (frame : Il_ground_frame_d 0 (il_window_args_m γ η J s) v)
    {G : N.Domain → Prop} (g : Generic_d N (j (v 6)) (j (v 7)) (j (v 6)) G) :
    let kn := ZF.modelsKP (ZFC.models_zf_l zc)
    let F := ext_structure_l (il_weak_names_l kn wn (j (v 6))) G
    ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC),
      (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
      (∀ x y, F.mem y (f x) ↔ ∃ a, M.mem a x ∧ f a = y) ∧
      Il_original_window_result_d (ZFC.models_zf_l zfc) (f ∘ s) (f γ) (f η) (f J)
        (∃ q, G (j q) ∧ Check_forces_at_d (v 6) (v 7) (v 6) q
          (il_frame_test_m 0 il_window_fixed_m) (il_frame_values_m (il_window_args_m γ η J s) v))
        (Il_original_bad_d kp γ χ η J)
        (Il_bad_window_d (ZFC.models_zf_l zc) (j (s 0)) (j (s 3)) (j (s 4)) (j (s 5)) (j J) (j γ) (j η) (j (s 9))) := by
  let a := il_window_args_m γ η J s
  have hw : M.IsOmega (a 0) := by
    obtain_dep ⟨_,_,_,_,_,h,_⟩ := seed
    exact h
  obtain_dep ⟨f,zfc,fmap,fi,full,read⟩ := il_aux_bad_window_l kp zc sep power enum wf wn j ji jf a hw v frame g
  let Z₀ := ZFC.models_zf_l zc
  let Z := ZFC.models_zf_l zfc
  let kn := ZF.modelsKP Z
  let F := ext_structure_l (il_weak_names_l (ZF.modelsKP Z₀) wn (j (v 6))) G
  obtain_dep ⟨wF,_,ops,code,_,_,root,_,kh,jh,_⟩ := il_window_seed_image_l kp Z power wf f fi full seed
  obtain_dep ⟨q,gq⟩ := g.inhabited
  obtain_dep ⟨k,kval,ki,kfull⟩ := il_weak_ground_image_l (ZF.modelsKP Z₀) (ZF.separates_l Z₀) wn (g.proper q gq).1 gq
  have commute : k ∘ j = f := funext fun x => Subtype.ext ((kval (j x)).trans (fmap x).symm)
  obtain_dep ⟨wN,_,_,_,_,_,_,trN,kN,_,_⟩ := il_window_seed_image_l kp Z₀ power wf j ji jf seed
  have wK : F.IsOmega (k (j (s 0))) := by
    change F.IsOmega ((k ∘ j) (s 0))
    rw [commute]
    exact wF
  have rootN := image_smem_l j ji jf kp (ZF.modelsKP Z₀) src
  have kf := image_smdl_models_l k ki kfull (ZF.modelsKP Z₀) kn rootN.1 kH
  have thK := image_sc_theory_l k ki kfull Z₀ Z wN wK rootN.1 th
  have unK := image_sc_uniform_l k ki kfull Z₀ Z wN wK rootN trN kN un
  have kf' : ∀ h : ∃ x, F.mem x ((k ∘ j) (s 7)),
      (smdl_structure_l (kp_pair_l kn) (R := (k ∘ j) (s 8)) h).Models KP := fun _ => kf
  change Sc_theory_d _ ((k ∘ j) (s 0)) ((k ∘ j) (s 7)) ((k ∘ j) (s 8)) at thK
  change Sc_uniform_d _ ((k ∘ j) (s 0)) ((k ∘ j) (s 7)) ((k ∘ j) (s 8)) ((k ∘ j) (s 5)) at unK
  rw [commute] at kf' thK unK
  have kpF := kf' root.1.2.1
  have same : f (s 6) = f (v 1) := congrArg f (kp.1.eq_of_same_members (s 6) (v 1) fun p => by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,prod,_,_,_,_,_,_,_,_⟩ := seed
    exact (prod p).trans (frame.1.2.1 p).symm)
  have ops' := same ▸ ops
  refine_pack ⟨f,zfc,fmap,fi,full,root,kpF,thK,unK,?_⟩
  have compare := read (f (s 7)) (f (s 8)) root.1 kh jh kpF thK unK ops' code
  have ground : Il_bad_window_d Z (f (s 0)) (f (s 3)) (f (s 4)) (f (s 5)) (f J) (f γ) (f η) (f (s 9)) →
      Il_original_bad_d kp γ χ η J := by
    intro bad
    obtain_dep ⟨q,_,hq⟩ := compare.1.mpr bad
    exact_pack ⟨s,seed,v,frame,q,hq⟩
  refine ⟨compare.1,ground,fun bad => ground ?_⟩
  have moved := il_bad_window_image_l Z₀ Z k ki kfull wN wK rootN.1 kH.1 bad
  change Il_bad_window_d Z ((k ∘ j) (s 0)) ((k ∘ j) (s 3)) ((k ∘ j) (s 4)) ((k ∘ j) (s 5))
    ((k ∘ j) J) ((k ∘ j) γ) ((k ∘ j) η) ((k ∘ j) (s 9)) at moved
  rwa [commute] at moved

/-- 在可枚举的母背景上，从四参数地面见证指定的条件出发取实际泛型。
    该见证的规范种子与原先选定的种子逐槽相同，所得解释扩张仍可外部枚举。 -/
theorem il_aux_original_realize_l {N : Structure.{u}} (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo I H ν A ∧ M.IsSetSurjectiveOnto I H ν A)
    (wf : WellFounded M.mem) (wn : WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (h : Nat → N.Domain) (onto : Function.Surjective h)
    {γ χ η J : M.Domain} {s : Fin 10 → M.Domain} (seed : Il_window_seed_d kp γ χ η J s)
    (src : Smem_d I (s 9) (s 7) (s 8))
    (kH : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (R := j (s 8))
      (image_smem_l j ji jf kp (ZF.modelsKP (ZFC.models_zf_l zc)) src).1.2.1).Models KP)
    (th : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)))
    (un : Sc_uniform_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)) (j (s 5)))
    (bad : Il_original_bad_d kp γ χ η J) :
    ∃ (v : Fin 8 → M.Domain) (G : N.Domain → Prop),
      Generic_d N (j (v 6)) (j (v 7)) (j (v 6)) G ∧
      let F := ext_structure_l (il_weak_names_l (ZF.modelsKP (ZFC.models_zf_l zc)) wn (j (v 6))) G
      ∃ (f : M.Domain → F.Domain) (zfc : F.Models ZFC) (q : Nat → F.Domain),
        Function.Surjective q ∧
        (∀ x, (f x).val = ground_map_l N wn (j x)) ∧ Function.Injective f ∧
        (∀ x y, F.mem y (f x) ↔ ∃ a, M.mem a x ∧ f a = y) ∧
        Il_bad_window_d (ZFC.models_zf_l zfc) (f (s 0)) (f (s 3)) (f (s 4)) (f (s 5)) (f J) (f γ) (f η) (f (s 9)) := by
  obtain_dep ⟨s₀,h₀,v,frame,q,hq⟩ := bad
  have same := il_window_seed_unique_l kp h₀ seed
  subst s₀
  obtain_dep ⟨_,order,_⟩ := il_aux_collapse_order_l kp frame.1
  let kn := ZF.modelsKP (ZFC.models_zf_l zc)
  have ord := image_cond_order_l kp kn.1 j ji jf order
  obtain_dep ⟨G,g,gq⟩ := internal_generic_l ord h onto ((image_member_l j ji jf).mpr hq.1) (ji.ne hq.2.1)
  obtain_dep ⟨f,zfc,fmap,fi,full,_,_,_,_,read,_,_⟩ :=
    il_aux_original_bad_l kp zc sep power enum wf wn j ji jf seed src kH th un v frame g
  have empty : ∃ t, Name_d N (j (v 6)) t := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kn
    exact ⟨z,name_empty_l N (KP.exists_pair kn) (j (v 6)) z hz⟩
  obtain_dep ⟨r,hr⟩ := val_enumerated_l wn (ground_setlike_l N) (j (v 6)) empty G h onto
  exact_pack ⟨v,G,g,f,zfc,r,hr,fmap,fi,full,read.mp ⟨q,gq,hq⟩⟩

/-- 可枚举母背景中的实际坏史反推出四参数地面见证。
    辅助预算从原集合值产生，实际滤子由空有限条件启动。 -/
theorem il_aux_original_recover_l {N : Structure.{u}} (zc : N.Models ZFC)
    (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν H, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo I H ν A ∧ M.IsSetSurjectiveOnto I H ν A)
    (rank : Il_local_rank_d (M := M))
    (wf : WellFounded M.mem) (wn : WellFounded N.mem) (j : M.Domain → N.Domain)
    (ji : Function.Injective j) (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (h : Nat → N.Domain) (onto : Function.Surjective h)
    {γ χ η J : M.Domain} {s : Fin 10 → M.Domain} (seed : Il_window_seed_d kp γ χ η J s)
    (src : Smem_d I (s 9) (s 7) (s 8))
    (kH : (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (R := j (s 8))
      (image_smem_l j ji jf kp (ZF.modelsKP (ZFC.models_zf_l zc)) src).1.2.1).Models KP)
    (th : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)))
    (un : Sc_uniform_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zc))) (j (s 0)) (j (s 7)) (j (s 8)) (j (s 5)))
    (bad : Il_bad_window_d (ZFC.models_zf_l zc) (j (s 0)) (j (s 3)) (j (s 4)) (j (s 5))
      (j J) (j γ) (j η) (j (s 9))) : Il_original_bad_d kp γ χ η J := by
  let a := il_window_args_m γ η J s
  have hw : M.IsOmega (a 0) := by
    obtain_dep ⟨_,_,_,_,_,w,_⟩ := seed
    exact w
  obtain_dep ⟨v,frame⟩ := il_ground_frame_exists_l kp sep power rank 0 a hw
  obtain_dep ⟨space,order,_⟩ := il_aux_collapse_order_l kp frame.1
  obtain_dep ⟨q,empty,qω⟩ := hw.1.1
  have seq := Structure.IsSequenceOfLength.empty I empty
  have fq : M.IsSetFunctionFromTo I q q (v 5) := ⟨seq.2.1,seq.2.2,fun x hx => (empty x hx).elim⟩
  have qB := (space q).mpr ⟨q,qω,fq⟩
  have nq : q ≠ v 6 := fun eq => KP.mem_irrefl_d kp (v 6) (eq ▸ qB)
  let kn := ZF.modelsKP (ZFC.models_zf_l zc)
  have ord := image_cond_order_l kp kn.1 j ji jf order
  obtain_dep ⟨G,g,_⟩ := internal_generic_l ord h onto ((image_member_l j ji jf).mpr qB) (ji.ne nq)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,recover⟩ :=
    il_aux_original_bad_l kp zc sep power enum wf wn j ji jf seed src kH th un v frame g
  exact recover bad

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AuxiliaryWindowParameters
