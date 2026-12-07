import YesMetaZFC.Model.Forcing.Ground.SmallMeasureBase
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! # 实际小扩张中旧集合的子集数界 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
variable {B R b z : M.Domain} {G : M.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R z G

private set_predicate Sm_subset_pair_d / sm_subset_pair_m (b t r) in M :=
  ⟪∃ a p, kpair0_sat_l(r,a,p) ∧ Sm_hit_d(b,t,p,a)⟫

private set_predicate Sm_subset_value_d / sm_subset_value_m (D H A X) in M :=
  ⟪∀ a, a ∈ X ↔ a ∈ D ∧ ∃ p ∈ H, rd_entry0_sat_l(a,p,A)⟫

omit CM in
/-- 只要 D 非空，旧的 P(D×B) 大小界同时界住整个条件集。 -/
theorem sm_power_condition_bound_l (hZ : M.Models ZF) {D S P : M.Domain}
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP hZ)) S D B)
    (power : M.IsPowerSetOf P S) (ne : ∃ a, M.mem a D) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZ)) B P := by
  let K := kp_pair_l (ZF.modelsKP hZ)
  obtain_dep ⟨a,ad⟩ := ne
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  let φ : BinarySchema 1 := {code := closedₛ kpair0_m .newest (.bound 2) (.bound 1)}
  have sat b p : φ.denote ρ b p ↔ KPair_d M p a b := readₛ kpair0_sat_l hZ.1 ..
  obtain_dep ⟨f,ff⟩ := ZF.exists_setInjectionFromTo_of_denote hZ K φ ρ (source := B) (target := S)
    (fun b _ => ((K).total a b).imp fun p h => (sat b p).mpr h)
    (fun b _ p q hp hq => kpair_unique_l M hZ.1 ((sat b p).mp hp) ((sat b q).mp hq))
    (fun b p hb h => (prod p).mpr ⟨a,ad,b,hb,(sat b p).mp h⟩)
    (fun b c p _ _ hp hq => (kpair_injective_l M ((sat b p).mp hp) ((sat c p).mp hq)).2)
  obtain_dep ⟨g,gg⟩ := ZF.exists_singletonInjectionToPowerSet hZ K power
  exact ZF.exists_compositionInjection hZ K ff gg

/-- 用实际泛型集合求值地面的全部子集名字。在扩张中，旧 D 的幂集由原
    幂集 P(D×B) 的检查值满射覆盖。 -/
theorem sm_power_bound_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D S P : M.Domain} (prod : M.IsCartesianProduct I S D B) (power : M.IsPowerSetOf P S) :
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ Q, (E).IsPowerSetOf Q (e D) ∧ (E).CardinalLessOrEqual J Q (e P) := by
  let XE := E
  let ZE := preserves_zf_l O Z gen
  let J := kp_pair_l (ZF.modelsKP ZE)
  let kp := ZF.modelsKP Z
  have CE := preserves_zfc_l O CM gen
  obtain_dep ⟨H,filter,_⟩ := gen.value_set_l Z O e (fun a => (gval_check_map_l O Z gen hb e ec a (e a)).mpr rfl)
  obtain_dep ⟨Q,pow⟩ := ZF.exists_powerSet ZE (e D)
  let ρ : Env XE 2 := ⟨fun i => [H,e D].get i,fun _ => e D⟩
  let φ : BinarySchema 2 := {code := closedₛ sm_subset_value_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have val A X : φ.denote ρ A X ↔ Sm_subset_value_d (e D) H A X := readₛ sm_subset_value_sat_l ZE.1 ..
  obtain_dep ⟨F,ff,law⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J φ ρ (source := e P) (target := Q)
    (fun A _ => by
      let ξ : Env XE 2 := ⟨fun i => [A,H].get i,fun _ => e D⟩
      let ψ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)))}
      obtain_dep ⟨X,sep⟩ := ZF.separation_exists_d ZE ψ ξ (e D)
      have read a : XE.mem a X ↔ XE.mem a (e D) ∧ ∃ p, XE.mem p H ∧ Rd_entry_d a p A := by
        refine (sep a).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l ZE.1]
        rfl
      exact ⟨X,(val A X).mpr read⟩)
    (fun A _ X Y x y => ZE.1.eq_of_same_members X Y (fun a => ((val A X).mp x a).trans (((val A Y).mp y a).symm)))
    (fun A X _ x => (pow X).mpr (fun a ha => (((val A X).mp x a).mp ha).1))
  have onto : XE.IsSetSurjectiveOnto J F (e P) Q := by
    intro X xQ
    have sub := (pow X).mp xQ
    obtain_dep ⟨t,trace⟩ := sm_trace_l O gen hb ei ec sub
    let ξ : Env M 2 := ⟨fun i => [t,b].get i,fun _ => b⟩
    let ψ : UnarySchema 2 := {code := closedₛ sm_subset_pair_m (.bound 2) (.bound 1) .newest}
    obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z ψ ξ S
    have read r : M.mem r A ↔ M.mem r S ∧ Sm_subset_pair_d b t r :=
      (sep r).trans (and_congr_right fun _ => readₛ sm_subset_pair_sat_l Z.1 (ξ.push r) ..)
    have aP := (power A).mpr (fun r ra => ((read r).mp ra).1)
    refine ⟨e A,(image_member_l e ei ef).mpr aP,(law (e A) X).mpr
      ⟨(image_member_l e ei ef).mpr aP,(val (e A) X).mpr ?_⟩⟩
    intro x
    constructor
    · intro hx
      obtain ⟨a,ad,rfl⟩ := (ef D x).mp (sub x hx)
      obtain_dep ⟨p,hp,hit⟩ := (trace a).mp hx
      obtain_dep ⟨r,ar⟩ := (I).total a p
      have ra := (read r).mpr ⟨(prod r).mpr ⟨a,ad,p,(gen.proper p hp).1,ar⟩,a,p,ar,hit⟩
      exact_pack ⟨(image_member_l e ei ef).mpr ad,e p,(filter (e p)).mpr ⟨p,hp,rfl⟩,
        e r,image_kpair_l e ef ar,(image_member_l e ei ef).mpr ra⟩
    · rintro ⟨xd,p,ph,xp⟩
      obtain ⟨a,ad,rfl⟩ := (ef D x).mp xd
      obtain ⟨p₀,hp,rfl⟩ := (filter p).mp ph
      have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1
      obtain_dep ⟨r,ar,ra⟩ := (edge a p₀ A).mpr xp
      obtain_dep ⟨a',p',ap,hit⟩ := ((read r).mp ra).2
      obtain_dep ⟨ea,ep⟩ := kpair_injective_l M ap ar
      exact (trace a).mpr ⟨p₀,hp,ea ▸ ep ▸ hit⟩
  exact ⟨Q,pow,ZFC.surjection_bound_l J CE ff onto⟩

end YesMetaZFC.Model.Forcing.Internal
