import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateExists
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedShell

/-! # 相同实参数列上的模板布尔运算 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M E : Structure.{u}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l KE

variable (e : M.Domain → E.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)

include ei ef in
/-- 组合窗口内的三棵原树使用同一个实际参数列。地面排斥由可搬运的同步树秩证明。 -/
theorem co_family_template_exclude_l {ω Ω Λ A T S U : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) (s : M.mem S d.W) (u : M.mem U d.W)
    (no : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      Kq_value_d I ω d.Q d.F T v → Kq_value_d I ω d.Q d.F S v → ¬ Kq_value_d I ω d.Q d.F U v) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v → Kq_value_d J (e ω) (e d.Q) (e d.F) (e S) v →
        ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e U) v := by
  obtain_dep ⟨T',ht,_,t'⟩ := kq_normalized_tree_l CM d hw t n
  obtain_dep ⟨S',hs,_,s'⟩ := kq_normalized_tree_l CM d hw s n
  obtain_dep ⟨U',hu,_,u'⟩ := kq_normalized_tree_l CM d hw u n
  obtain_dep ⟨P,Q,F,V,pair,space,tree,both,ext⟩ :=
    tp_projection_inter_l Z hw d.pair d.pair d.words d.words ht hs
  have full : ∀ a y, M.mem y (id a) ↔ ∃ b, M.mem b a ∧ id b = y :=
    fun a y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have ground x (h : Tp_projection_d I ω ω Q F V x) : ¬ Tp_projection_d I ω ω d.Q d.F U' x := by
    have fx := fn0_of_function_l K (h.elim fun _ h => h.2.2.1)
    obtain_dep ⟨v,raw⟩ := kq_raw_decode_l Z d.n_pair fx n
    have vb i := (d.baire.2 (v i)).mpr (fn0_function_l K (raw.real_l.2 i))
    obtain_dep ⟨p,q⟩ := (both x).mp h
    exact fun r => no v vb
      ((t' M Z id (fun _ _ h => h) full d.baire v x raw).mp p)
      ((s' M Z id (fun _ _ h => h) full d.baire v x raw).mp q)
      ((u' M Z id (fun _ _ h => h) full d.baire v x raw).mp r)
  have dis := tp_disjoint_image_l Z ZE e ei ef hw ba.1 (ZFC.dc_l I CM hw)
    pair d.pair space d.words tree hu ground
  intro v vC h₁ h₂ h₃
  obtain_dep ⟨x,raw⟩ := kq_raw_encode_l ZE (kq_digits_image_l Z ZE e ei ef d.n_pair) v
    (fun i => fn0_of_function_l KE ((ba.2 _).mp (vC i)))
  exact dis x ((ext E ZE e ei ef ba.1 x).mpr
    ⟨(t' E ZE e ei ef ba v x raw).mpr h₁,(s' E ZE e ei ef ba v x raw).mpr h₂⟩)
    ((u' E ZE e ei ef ba v x raw).mpr h₃)

/-- 同一对补树的逐列关系直接应用到该列的规范载荷。 -/
theorem kq_value_complement_l {N : Structure.{u}} (ZN : N.Models ZF) {ω B Q F T S : N.Domain}
    {n : Nat} (ba : Baire_d (kp_pair_l (ZF.modelsKP ZN)) ω B) (v : Fin n → N.Domain) (vB : ∀ i, N.mem (v i) B)
    (comp : ∀ x, Fn0_d ω ω x → (Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) ω ω Q F T x ↔
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) ω ω Q F S x)) :
    Kq_value_d (kp_pair_l (ZF.modelsKP ZN)) ω Q F T v ↔ ¬ Kq_value_d (kp_pair_l (ZF.modelsKP ZN)) ω Q F S v := by
  let KN := ZF.modelsKP ZN
  let IN := kp_pair_l KN
  obtain_dep ⟨a,na⟩ := num_exists_l KN n
  obtain_dep ⟨s,ws⟩ := wt_seq_exists_l IN KN v
  obtain_dep ⟨b,_,pack,_⟩ := rs_pack_exists_l ZN ba (num_mem_l ZN.1 ba.1 na) (ws.function_l IN KN na vB)
  exact (kq_value_iff_l ZN ws pack).symm.trans ((comp b pack.1.1).trans
    (not_congr (kq_value_iff_l ZN ws pack)))

include ei ef in
/-- 从准备族的原补对与地面逐列等价，得到同一扩张中两份原模板的逐列等价。 -/
theorem co_family_template_agree_l {ω Ω Λ A T S T' S' : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) (s : M.mem S d.W) (t' : M.mem T' d.W) (s' : M.mem S' d.W)
    (p : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T v ↔ ¬ Kq_value_d I ω d.Q d.F S v))
    (p' : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T' v ↔ ¬ Kq_value_d I ω d.Q d.F S' v))
    (pe : ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e S) v))
    (pe' : ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T') v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e S') v))
    (same : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T v ↔ Kq_value_d I ω d.Q d.F T' v)) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ Kq_value_d J (e ω) (e d.Q) (e d.F) (e T') v) := by
  have out := co_family_template_exclude_l CM ZE e ei ef d hw ba t t s'
    (fun v h ht _ => (p' v h).mp ((same v h).mp ht))
  have back := co_family_template_exclude_l CM ZE e ei ef d hw ba t' t' s
    (fun v h ht _ => (p v h).mp ((same v h).mpr ht))
  exact fun v h => ⟨fun ht => (pe' v h).mpr (out v h ht ht),fun ht => (pe v h).mpr (back v h ht ht)⟩

include ei ef in
/-- 地面逐列互补的两份正表示在扩张中仍互补。缺少某一正枝时使用原负树的覆盖。 -/
theorem co_family_template_neg_l {ω Ω Λ A T S T' S' : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) (s : M.mem S d.W) (t' : M.mem T' d.W) (s' : M.mem S' d.W)
    (p : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T v ↔ ¬ Kq_value_d I ω d.Q d.F S v))
    (p' : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T' v ↔ ¬ Kq_value_d I ω d.Q d.F S' v))
    (pe : ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e S) v))
    (pe' : ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T') v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e S') v))
    (opp : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F T v ↔ ¬ Kq_value_d I ω d.Q d.F T' v)) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e T') v) := by
  have pos := co_family_template_exclude_l CM ZE e ei ef d hw ba t t t'
    (fun v h ht _ => (opp v h).mp ht)
  have neg := co_family_template_exclude_l CM ZE e ei ef d hw ba s s s' (fun v h hs _ hs' =>
    (p v h).mp ((opp v h).mpr (fun ht => (p' v h).mp ht hs')) hs)
  exact fun v h => ⟨fun ht => pos v h ht ht,fun ht =>
    (pe v h).mpr (fun hs => neg v h hs hs (Classical.byContradiction (fun hn => ht ((pe' v h).mpr hn))))⟩

include ei ef in
/-- 合取的反向蕴涵同时检查两棵正树与合取负树，因此保留三重相容性。 -/
theorem co_family_template_conj_l {ω Ω Λ A : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    {T S : Fin 3 → M.Domain} (tf : ∀ i, M.mem (T i) d.W) (sf : ∀ i, M.mem (S i) d.W)
    (p : ∀ i : Fin 3, ∀ v : Fin n → M.Domain, (∀ j, M.mem (v j) d.B) →
      (Kq_value_d I ω d.Q d.F (T i) v ↔ ¬ Kq_value_d I ω d.Q d.F (S i) v))
    (pe : ∀ i : Fin 3, ∀ v : Fin n → E.Domain, (∀ j, E.mem (v j) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e (T i)) v ↔ ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e (S i)) v))
    (same : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) →
      (Kq_value_d I ω d.Q d.F (T 0) v ↔ Kq_value_d I ω d.Q d.F (T 1) v ∧ Kq_value_d I ω d.Q d.F (T 2) v)) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e (T 0)) v ↔
        Kq_value_d J (e ω) (e d.Q) (e d.F) (e (T 1)) v ∧ Kq_value_d J (e ω) (e d.Q) (e d.F) (e (T 2)) v) := by
  have one := co_family_template_exclude_l CM ZE e ei ef d hw ba (tf 0) (tf 0) (sf 1)
    (fun v hv ht _ => (p 1 v hv).mp ((same v hv).mp ht).1)
  have two := co_family_template_exclude_l CM ZE e ei ef d hw ba (tf 0) (tf 0) (sf 2)
    (fun v hv ht _ => (p 2 v hv).mp ((same v hv).mp ht).2)
  have reverse := co_family_template_exclude_l CM ZE e ei ef d hw ba (tf 1) (tf 2) (sf 0)
    (fun v hv ht hu => (p 0 v hv).mp ((same v hv).mpr ⟨ht,hu⟩))
  exact fun v hv => ⟨fun ht => ⟨(pe 1 v hv).mpr (one v hv ht ht),(pe 2 v hv).mpr (two v hv ht ht)⟩,
    fun ⟨ht,hu⟩ => (pe 0 v hv).mpr (reverse v hv ht hu)⟩

include ei ef in
private theorem co_family_template_empty_l {ω Ω Λ A T : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) {φ : Rt_form_m n} (b : Kq_template_d I ω A d.B d.Q d.F T φ)
    (no : ∀ v : Fin n → M.Domain, (∀ i, M.mem (v i) d.B) → ¬ Rt_truth_d A d.B φ v) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v := by
  have dis := co_family_template_exclude_l CM ZE e ei ef d hw ba t t t (fun v hv h _ _ =>
    no v hv ((b.value_l CM v hv).mp h))
  exact fun v h p => dis v h p p p

include ei ef in
theorem co_family_template_false_l {ω Ω Λ A T : M.Domain} {C : E.Domain} {n : Nat}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) (b : Kq_template_d I ω A d.B d.Q d.F T (.falsum (n := n))) :
    ∀ v : Fin n → E.Domain, (∀ i, E.mem (v i) C) →
      ¬ Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v :=
  co_family_template_empty_l CM ZE e ei ef d hw ba t b (fun _ _ h => h)

private theorem kq_real_nonmember_l {N : Structure.{u}} (z : N.Models ZF) {ω x y : N.Domain}
    (hw : N.IsOmega ω) (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y) : ¬ N.mem x y := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l (kp_pair_l kp) z (hw.isOrdinal kp)
  exact fun h => (rc_real_rank_l z hw rank fx).2 ((rc_real_rank_l z hw rank fy).1 _ h)

include ei ef in
/-- 每个实数的图条目在 Vω 中，完整实数图在 Vω 外。隶属原子据此在两侧解释。 -/
theorem co_family_template_member_l {ω Ω Λ A T : M.Domain} {C : E.Domain} {n : Nat} {i j : Fin n}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (ba : Baire_d J (e ω) C)
    (t : M.mem T d.W) (b : Kq_template_d I ω A d.B d.Q d.F T (.member i j)) :
    ∀ v : Fin n → E.Domain, (∀ k, E.mem (v k) C) →
      (Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) v ↔ E.mem (v i) (v j)) := by
  have no := co_family_template_empty_l CM ZE e ei ef d hw ba t b (fun v h =>
    kq_real_nonmember_l Z hw (fn0_of_function_l K ((d.baire.2 _).mp (h i)))
      (fn0_of_function_l K ((d.baire.2 _).mp (h j))))
  intro v h
  have f k := fn0_of_function_l KE ((ba.2 _).mp (h k))
  exact iff_of_false (no v h) (kq_real_nonmember_l ZE ba.1 (f i) (f j))

end YesMetaZFC.SetTheory.Pmax
