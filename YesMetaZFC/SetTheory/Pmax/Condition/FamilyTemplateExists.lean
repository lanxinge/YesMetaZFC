import YesMetaZFC.SetTheory.Pmax.Condition.FamilyBudget
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNormalize
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionForcing

/-! # 准备族相邻模板在实际小泛型扩张中的实数量词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 读取原模板在指定参数列上的正投影。各次读取使用同一规范载荷。 -/
noncomputable def Kq_value_d (J : kpair_convention_l.Interpretation M) (ω Q F T : M.Domain)
    {n : Nat} (v : Fin n → M.Domain) : Prop :=
  ∃ s b, Wt_seq_d J v s ∧ Rs_pack_d J ω s b ∧ Tp_projection_d J ω ω Q F T b

theorem kq_value_iff_l (z : M.Models ZF) {n : Nat} {ω Q F T s b : M.Domain} {v : Fin n → M.Domain}
    (ws : Wt_seq_d (kp_pair_l (ZF.modelsKP z)) v s) (pack : Rs_pack_d (kp_pair_l (ZF.modelsKP z)) ω s b) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP z)) ω ω Q F T b ↔ Kq_value_d (kp_pair_l (ZF.modelsKP z)) ω Q F T v := by
  refine ⟨fun h => ⟨s,b,ws,pack,h⟩,?_⟩
  rintro ⟨t,c,wt,pc,h⟩
  have et := wt.unique_l (kp_pair_l (ZF.modelsKP z)) z.1 ws
  subst t
  exact (rs_pack_unique_l z pc pack) ▸ h

theorem kq_normalized_tree_l {ω Ω Λ A T : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ht : M.mem T d.W) (n : Nat) :
    ∃ S, Tree_d d.F S ∧
      (∀ r, Fn0_d ω ω r → (Tp_projection_d I ω ω d.Q d.F S r ↔ Td_measured_projection_d ω d.P d.Q S d.U r)) ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) →
        ∀ {B}, Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) B →
        ∀ (v : Fin n → E.Domain) r, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e d.Jω) v r →
          (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e ω) (e d.Q) (e d.F) (e S) r ↔
            Kq_value_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e d.Q) (e d.F) (e T) v) := by
  obtain_dep ⟨o,no,_⟩ := hw.1.1
  obtain_dep ⟨L,J,prod,fn,tab⟩ := kq_pair_table_l Z hw
  obtain_dep ⟨g,map,eval⟩ := kq_normalize_l Z hw no prod d.n_pair fn tab d.real_words n
  obtain_dep ⟨S,tree,pull⟩ := tp_prefix_pull_l Z (P := d.P) map d.real_words d.words (d.tree T ht)
  refine ⟨S,tree,?_,?_⟩
  · intro r fr
    obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fr n
    obtain_dep ⟨s,b,ws,bB,pack,ev⟩ := eval M Z id (fun _ _ h => h) (fun a y => ⟨fun h => ⟨y,h,rfl⟩,
      fun ⟨_,h,e⟩ => e ▸ h⟩) d.baire v r raw
    have abs := pull.projection_l Z map hw d.real_words d.words d.pair fr pack.1.1 ev
    have measure := pull.measured_l Z (U := d.U) map hw d.real_words d.words d.pair fr pack.1.1 ev
    exact abs.trans ((Iff.intro (d.represent T ht b)
      (fun h => h.branch_l Z CM hw d.pair d.words pack.1.1)).trans measure.symm)
  · intro E ZE e ei ef B ba v r raw
    let KE := ZF.modelsKP ZE
    let J := kp_pair_l KE
    obtain_dep ⟨s,b,ws,bB,pack,ev⟩ := eval E ZE e ei ef ba v r raw
    have pull' := pull.image_l Z ZE e ei ef hw ba.1 map d.words
    have p := pull'.projection_l ZE (pf_map_image_l Z ZE e ei ef map) ba.1
      (image_fseq_l Z ZE e ei ef hw ba.1 d.real_words) (image_fseq_l Z ZE e ei ef hw ba.1 d.words)
      (image_product_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef d.pair) raw.real_l.1 pack.1.1 ev
    exact p.trans (kq_value_iff_l ZE ws pack)

theorem Kq_template_d.value_l {k : Nat} {ω A B Q F U : M.Domain} {ψ : Rt_form_m k}
    (repr : Kq_template_d I ω A B Q F U ψ) (v : Fin k → M.Domain) (vB : ∀ i, M.mem (v i) B) :
    Kq_value_d I ω Q F U v ↔ Rt_truth_d A B ψ v := by
  obtain_dep ⟨s,b,ws,_,pack,h⟩ := repr v vB
  exact (kq_value_iff_l Z ws pack).symm.trans h

/-- 地面的实数量词方程沿实际小强迫成立。绑定值在扩张的完整实数域中取值，
    父树与子树仍是准备族中的原树。 -/
theorem co_family_template_exists_l {ω Ω Λ A T S W τ : M.Domain} {n : Nat} {φ : Rt_form_m (n+1)}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (oβ : M.IsOrdinal d.β)
    (tW : M.mem T d.W) (sW : M.mem S d.W)
    (parent : Kq_template_d I ω A d.B d.Q d.F T (.existsR φ)) (child : Kq_template_d I ω A d.B d.Q d.F S φ)
    (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    {B R V W' μ b : M.Domain} (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (gb : G b) (ei : Function.Injective e)
    (ef : ∀ a x, (extension_l M Z B R B G).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (μβ : M.mem μ d.β) (vp : M.IsCartesianProduct I V ω B) (wp : M.IsPowerSetOf W' V)
    (wsize : M.CardinalLessOrEqual I W' μ) :
    let E := extension_l M Z B R B G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∀ {C}, Baire_d J (e ω) C → ∀ (v : Fin n → E.Domain), (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔
        ∃ y, E.mem y C ∧ Kq_value_d J (e ω) (e d.Q) (e d.F) (e S) (Fin.cases y v)) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  have ωβ := oβ.transitive d.χ d.measure_lt ω d.omega_lt
  obtain_dep ⟨T',t',tm,te⟩ := kq_normalized_tree_l CM d hw tW n
  obtain_dep ⟨S',s',sm,se⟩ := kq_normalized_tree_l CM d hw sW (n+1)
  have full : ∀ a y, M.mem y (id a) ↔ ∃ b, M.mem b a ∧ id b = y :=
    fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have make {x y r : M.Domain} {k : Nat} {v : Fin k → M.Domain}
      (raw : Kq_raw_d I ω d.Jω v x) (fy : Fn0_d ω ω y) (fr : Fn0_d ω ω r)
      (p : Rp_d I d.Jω x y r) : Kq_raw_d I ω d.Jω (Fin.cases y v) r :=
    ⟨fr,fy,x,raw,p⟩
  have consB {y : M.Domain} {v : Fin n → M.Domain} (yB : M.mem y d.B) (vB : ∀ i, M.mem (v i) d.B) :
      ∀ i, M.mem (Fin.cases y v i) d.B := Fin.cases yB vB
  have same x (fx : Fn0_d ω ω x) :
      Tp_projection_d I ω ω d.Q d.F T' x ↔ ∃ y r, Fn0_d ω ω y ∧ Rp_d I d.Jω x y r ∧
        Tp_projection_d I ω ω d.Q d.F S' r := by
    obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
    have vB i := (d.baire.2 (v i)).mpr (fn0_function_l K (raw.real_l.2 i))
    refine (te M Z id (fun _ _ h => h) full d.baire v x raw).trans ((parent.value_l CM v vB).trans ?_)
    change (∃ y, M.mem y d.B ∧ Rt_truth_d A d.B φ (Fin.cases y v)) ↔ _
    constructor
    · rintro ⟨y,yB,h⟩
      have fy := (d.baire.2 y).mp yB
      obtain_dep ⟨r,fr,pair⟩ := rp_exists_l I Z d.n_pair (fn0_function_l K fx) fy
      let w : Fin (n+1) → M.Domain := Fin.cases y v
      have p := se M Z id (fun _ _ h => h) full d.baire w r
        (make raw (fn0_of_function_l K fy) (fn0_of_function_l K fr) pair)
      have h' := (child.value_l CM w (consB yB vB)).mpr h
      exact ⟨y,r,fn0_of_function_l K fy,pair,p.mpr h'⟩
    · rintro ⟨y,r,fy,pair,h⟩
      have fr := fn0_of_function_l K (rp_type_l I Z d.n_pair (fn0_function_l K fx) (fn0_function_l K fy) pair)
      have yB := (d.baire.2 y).mpr (fn0_function_l K fy)
      let w : Fin (n+1) → M.Domain := Fin.cases y v
      have p := se M Z id (fun _ _ h => h) full d.baire w r (make raw fy fr pair)
      exact ⟨y,yB,(child.value_l CM w (consB yB vB)).mp (p.mp h)⟩
  have lift := rq_forcing_exists_l CM hw d.pair d.n_pair d.words s' d.count_measures d.pool sm d.pair
    d.words t' d.count_measures d.pool tm same pow size oβ ωβ τβ O gen e gb ei ef ec μβ vp wp wsize
  dsimp only
  intro C ba v vC
  have digits := kq_digits_image_l Z ZE e ei ef d.n_pair
  obtain_dep ⟨x,raw⟩ := kq_raw_encode_l ZE digits v (fun i => fn0_of_function_l KE ((ba.2 (v i)).mp (vC i)))
  have fx := raw.real_l.1
  refine (te E ZE e ei ef ba v x raw).symm.trans ((lift x fx).trans ?_)
  have make' {y r} (fy : Fn0_d (e ω) (e ω) y)
      (fr : Fn0_d (e ω) (e ω) r) (p : Rp_d J (e d.Jω) x y r) :
      Kq_raw_d J (e ω) (e d.Jω) (Fin.cases y v) r := ⟨fr,fy,x,raw,p⟩
  constructor
  · rintro ⟨y,r,fy,pair,h⟩
    have fr := fn0_of_function_l KE (rp_type_l J ZE digits (fn0_function_l KE fx) (fn0_function_l KE fy) pair)
    exact ⟨y,(ba.2 y).mpr (fn0_function_l KE fy),(se E ZE e ei ef ba _ r (make' fy fr pair)).mp h⟩
  · rintro ⟨y,yC,h⟩
    have fy := (ba.2 y).mp yC
    obtain_dep ⟨r,fr,pair⟩ := rp_exists_l J ZE digits (fn0_function_l KE fx) fy
    exact ⟨y,r,fn0_of_function_l KE fy,pair,
      (se E ZE e ei ef ba _ r (make' (fn0_of_function_l KE fy) (fn0_of_function_l KE fr) pair)).mpr h⟩

end YesMetaZFC.SetTheory.Pmax
