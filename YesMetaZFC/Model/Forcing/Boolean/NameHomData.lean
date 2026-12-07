import YesMetaZFC.Model.Forcing.Boolean.RegularSet
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Boolean.GenericName
import YesMetaZFC.Model.Forcing.Boolean.RegularValues
import YesMetaZFC.Model.Forcing.Boolean.ConditionValue
import YesMetaZFC.SetTheory.Boolean.CompleteSyntax

section _merged_0_HitValue
/-! # 名字命中旧集合的正则开真值

在完整正则开域上使用“τ 命中 check(U)”；不把条件域的成员图直接当作
完备代数之间的映射。图及各真值集合均由原模型的分离、替换构造。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Hit_body_formula_d / hit_body_m (x0 x1) bound in M satisfies hit_body_formula_l :=
  ⟪∃ x, x ∈ x1 ∧ x ∈ x0⟫

theorem hit_body_closed_l : hit_body_m.FreeClosed := by
  simp only [hit_body_m,Definitional.Formula.FreeClosed]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

noncomputable def hit_force_m {n} (B R z p a τ : Term n) : Formula 1 n :=
  force_at_m hit_body_m (Fin.cases τ (fun _ => a)) B R z p

@[simp] theorem hit_force_closed_l {n} (B R z p a τ : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = [])
    (hp : p.freeSupport = []) (ha : a.freeSupport = []) (hτ : τ.freeSupport = []) :
    (hit_force_m B R z p a τ).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ hit_body_closed_l (Fin.cases hτ (fun _ => ha)) hB hR hz hp

noncomputable def Hit_d (B R z b τ U p : M.Domain) : Prop := ∃ a, Check_d M b U a ∧
  Forces_d M B R z hit_body_m ⟨Fin.cases τ (fun _ => a),fun _ => τ⟩ p

theorem hit_force_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z p a τ : Term n) :
    Formula.satisfies ρ (hit_force_m B R z p a τ) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) hit_body_m
        ⟨Fin.cases (τ.eval ρ) (fun _ => a.eval ρ), fun _ => τ.eval ρ⟩ (p.eval ρ) :=
  (force_at_sat_l hit_body_m ρ _ B R z p).trans
    (forces_env_l hE hit_body_m hit_body_closed_l _ _ (Fin.cases rfl (fun _ => rfl)) _)

set_predicate existing Hit_d / hit_m (B R z b τ U p) in M :=
  ⟪∃ a, check_sat_l(b, U, a) ∧ hit_force_sat_l(B, R, z, p, a, τ)⟫

variable (hZF : M.Models ZF) in
set_predicate Bv_hit_d / bv_hit_m (B R z b τ U V) in M using hZF.1 :=
  ⟪∀ p, p ∈ V ↔ (p ∈ B ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧ hit_sat_l(B, R, z, b, τ, U, p))⟫


variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
include hZF

theorem bv_hit_exists_l (B R z b τ U : M.Domain) : ∃ V, Bv_hit_d B R z b τ U V := by
  let ρ : Env M 6 := ⟨fun i => [B,R,z,b,τ,U].get i,fun _ => B⟩
  let φ : UnarySchema 6 := {
    code := closedₛ .conj (Formula.extensionalNe .newest (.bound 3))
      (hit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest) }
  obtain_dep ⟨V,values⟩ := ZF.separation_exists_d hZF φ ρ B
  refine ⟨V,fun p => (values p).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ,Formula.satisfies_conj_iff,Formula.extensionalNe,Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1,hit_sat_l hZF.1]
  rfl

theorem Bv_hit_d.read_l {B R z b τ U V a : M.Domain} (value : Bv_hit_d B R z b τ U V)
    (check : Check_d M b U a) (p : M.Domain) : M.mem p V ↔ M.mem p B ∧ p ≠ z ∧
      Forces_d M B R z hit_body_m ⟨Fin.cases τ (fun _ => a),fun _ => τ⟩ p := by
  apply (value p).trans
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨c,hc,force⟩ => check_unique_l M hZF.1 (check_ind_l M hZF) b U c a hc check ▸ force,
    fun force => ⟨a,check,force⟩⟩

theorem Bv_hit_d.regular_l {B R z b τ U V : M.Domain} (value : Bv_hit_d B R z b τ U V)
    (O : Cond_order_d M B R z) (hb : M.mem b B) (name : Name_d M B τ) : Ropen_d B R z V := by
  obtain_dep ⟨a,check,na,_⟩ := zf_check_l M hZF hb U
  let ρ : Env M 2 := ⟨Fin.cases τ (fun _ => a),fun _ => τ⟩
  have names : ∀ t : Term 2, Name_d M B (t.eval ρ) := by
    intro t; cases t with
    | free _ => exact name
    | bound i => exact Fin.cases name (fun _ => na) i
  have regular := forces_regular_l O hZF hit_body_m ρ names
  have read := value.read_l hZF check
  refine ⟨fun p hp => ⟨((read p).mp hp).1,((read p).mp hp).2.1⟩,?_,?_⟩
  · intro p q hp hq h
    exact (read q).mpr ⟨hq.1,hq.2.1,regular.1 p q hp hq ((read p).mp h).2.2⟩
  · intro p hp hz dense
    exact (read p).mpr ⟨hp,hz,regular.2 p hp hz (fun q hq => (dense q hq).imp
      fun r hr => ⟨hr.1,((read r).mp hr.2).2.2⟩)⟩

theorem Bv_hit_d.value_l {B R z b τ U V : M.Domain} (value : Bv_hit_d B R z b τ U V)
    (O : Cond_order_d M B R z) {G : M.Domain → Prop} (generic : Generic_d M B R z G) (hb : G b)
    {H : (extension_l M hZF B R z G).Domain} (valueH : Qval_d M B R z G τ H)
    (j : M.Domain → (extension_l M hZF B R z G).Domain)
    (full : ∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a)) :
    (∃ p, G p ∧ M.mem p V) ↔ ∃ q, M.mem q U ∧ (extension_l M hZF B R z G).mem (j q) H := by
  obtain_dep ⟨a,check,_,_⟩ := zf_check_l M hZF (generic.proper b hb).1 U
  let ρ : Env M 2 := ⟨Fin.cases τ (fun _ => a),fun _ => τ⟩
  let η : Env (extension_l M hZF B R z G) 2 := ⟨Fin.cases H (fun _ => j U),fun _ => H⟩
  have values : Env_val_d hZF ρ η := by
    intro t; cases t with
    | free _ => exact valueH
    | bound i => exact Fin.cases valueH (fun _ => checks U a check) i
  apply Iff.trans (exists_congr fun p => and_congr_right fun hp =>
    (value.read_l hZF check p).trans ⟨fun h => h.2.2,fun h => ⟨(generic.proper p hp).1,(generic.proper p hp).2,h⟩⟩)
  apply (forcing_truth_l O hZF generic hit_body_m hit_body_closed_l ρ η values).trans
  change (∃ x, (extension_l M hZF B R z G).mem x (j U) ∧ (extension_l M hZF B R z G).mem x H) ↔ _
  exact ⟨fun ⟨x,hx,hH⟩ => ((full U x).mp hx).elim fun q hq => ⟨q,hq.1,hq.2.symm ▸ hH⟩,
    fun ⟨q,hq,hH⟩ => ⟨j q,(full U (j q)).mpr ⟨q,hq,rfl⟩,hH⟩⟩

theorem bv_hit_graph_l (B R z b τ K : M.Domain) : ∃ P F, M.IsPowerSetOf P B ∧
    M.IsSetFunctionFromTo I F K P ∧ ∀ U V, Entry_d M U V F ↔ M.mem U K ∧ Bv_hit_d B R z b τ U V := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet hZF B
  let ρ : Env M 5 := ⟨fun i => [B,R,z,b,τ].get i,fun _ => B⟩
  let φ : BinarySchema 5 := { code := closedₛ bv_hit_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  have sat U V : φ.denote ρ U V ↔ Bv_hit_d B R z b τ U V := readₛ bv_hit_sat_l hZF ..
  obtain_dep ⟨F,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := K) (target := P)
    (fun U _ => (bv_hit_exists_l hZF B R z b τ U).imp fun V hv => (sat U V).mpr hv)
    (fun U _ V W hv hw => hZF.1.eq_of_same_members V W (fun p => ((sat U V).mp hv p).trans ((sat U W).mp hw p).symm))
    (fun U V _ hv => (power V).mpr (fun p hp => (((sat U V).mp hv p).mp hp).1))
  exact ⟨P,F,power,fn,fun U V => (values U V).trans (and_congr_right fun _ => sat U V)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_HitValue

section _merged_1_NameHomData
/-! # 原泛型名字所诱导的实际完备化图

源是小条件序的内部正则开完备化，目标是大条件 p 的主区间。
每个源正则开集的值为其命中真值与 p 的主正则开集之交。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

structure Nh_d (B R z b p Q T w 𝒟 τ K S e C L V d F : M.Domain) : Prop where
  big : Cond_order_d M B R z
  small : Cond_order_d M Q T w
  base : M.mem b B
  positive : M.mem p B ∧ p ≠ z
  below : Entry_d M p b R
  power : M.IsPowerSetOf 𝒟 Q
  name : Gn_d B R z b Q T w 𝒟 τ p
  family : ∀ U, M.mem U K ↔ Ropen_d Q T w U
  empty : ∀ q, ¬ M.mem q e
  order : ∀ U W, Entry_d M U W S ↔ M.mem U K ∧ M.mem W K ∧ M.MemberSubset U W
  source : BooleanZF.Cba_d I K S e
  cone : Ropen_d B R z C
  point : M.mem p C
  minimal : ∀ U, Ropen_d B R z U → M.mem p U → M.MemberSubset C U
  localFamily : ∀ X, M.mem X L ↔ Ropen_d B R z X ∧ M.MemberSubset X C
  localEmpty : ∀ q, ¬ M.mem q d
  localOrder : ∀ X Y, M.mem X L → M.mem Y L → (Entry_d M X Y V ↔ M.MemberSubset X Y)
  target : BooleanZF.Cba_d I L V d
  function : M.IsSetFunctionFromTo I F K L
  graph : ∀ U X, Entry_d M U X F → ∃ W, Bv_hit_d B R z b τ U W ∧
    ∀ q, M.mem q X ↔ M.mem q W ∧ M.mem q C

theorem nh_exists_l {B R z b p Q T w 𝒟 τ : M.Domain} (O : Cond_order_d M B R z)
    (small : Cond_order_d M Q T w) (hb : M.mem b B) (hp : M.mem p B) (hz : p ≠ z)
    (pb : Entry_d M p b R) (power : M.IsPowerSetOf 𝒟 Q) (name : Gn_d B R z b Q T w 𝒟 τ p) :
    ∃ K S e C L V d F, Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F := by
  obtain_dep ⟨K,S,e,family,empty,order,source⟩ := ropen_completion_l hZF small
  obtain_dep ⟨J,V,d,largeFamily,largeEmpty,largeOrder,large⟩ := ropen_completion_l hZF O
  obtain_dep ⟨C,cone,point,minimal⟩ := ropen_condition_l hZF O hp hz
  obtain_dep ⟨L,interval⟩ := BooleanZF.bi_exists_l I hZF J V C ((largeFamily C).mpr cone)
  have target := interval.complete_l I large
  obtain_dep ⟨P,projection,project⟩ := interval.project_l I hZF large.toBoolean_d
  obtain_dep ⟨_,F₀,_,fn₀,graph₀⟩ := bv_hit_graph_l hZF B R z b τ K
  have fn₀ : M.IsSetFunctionFromTo I F₀ K J := ⟨fn₀.1,fn₀.2.1,fun U hU => by
    obtain_dep ⟨W,_,uw⟩ := fn₀.2.2 U hU
    exact ⟨W,(largeFamily W).mpr (((graph₀ U W).mp uw).2.regular_l hZF O hb name.1),uw⟩⟩
  obtain_dep ⟨F,fn,compose⟩ := ZF.exists_compositionFunction hZF I fn₀ projection.function
  have localFamily X : M.mem X L ↔ Ropen_d B R z X ∧ M.MemberSubset X C := by
    apply (interval.carrier X).trans
    exact ⟨fun h => ⟨(largeFamily X).mp h.1,((largeOrder X C).mp h.2).2.2⟩,
      fun h => ⟨(largeFamily X).mpr h.1,(largeOrder X C).mpr ⟨(largeFamily X).mpr h.1,interval.bound,h.2⟩⟩⟩
  refine_pack ⟨K,S,e,C,L,V,d,F,⟨O,small,hb,⟨hp,hz⟩,pb,power,name,family,empty,order,source,cone,point,minimal,
    localFamily,largeEmpty,?_,target,fn,?_⟩⟩
  · intro X Y hx hy
    exact (largeOrder X Y).trans (and_iff_right ((interval.carrier X).mp hx).1 |>.trans
      (and_iff_right ((interval.carrier Y).mp hy).1))
  · intro U X ux
    obtain_dep ⟨_,W,uw,wx⟩ := (compose U X).mp ux
    exact ⟨W,((graph₀ U W).mp uw).2,ropen_meet_values_l hZF largeFamily largeOrder large.toBoolean_d
      (fn₀.output_mem_of_pairMember uw) interval.bound ((project W X).mp wx).2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_NameHomData
