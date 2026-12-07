import YesMetaZFC.Model.SetTheory.EM.Blueprint
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.EM.ParameterReading

/-! # 源公式蓝图直接给出的项原子

原子由共同规范项、实际编译码和蓝图任务成员关系定义，不引用项的取值核。
随后从实际不可分辨元组读取同一个任务，证明蓝图原子等价于真实项值的原子。
这里只处理有序不可分辨集中的指标，尚不宣称任意序型的运输或塔极限 sharp 识别。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def bp_seed_l {B κ : M.Domain} : ({x // M.mem x B} ⊕ {x // M.mem x κ}) → M.Domain :=
  Sum.elim Subtype.val Subtype.val

noncomputable abbrev Bp_term_m (ω B κ T : M.Domain) :=
  Wt_term_m ({x // M.mem x B} ⊕ {x // M.mem x κ}) (St_label_m I ω T)

noncomputable def Bp_supported_d {ω B κ T : M.Domain} (H : M.Domain) (s : Bp_term_m I ω B κ T) : Prop :=
  ∀ x, x ∈ s.ord_support → M.mem x.val H

section
variable {N : Structure.{u}} {ω T : M.Domain} {d : Nat} (member : Bool)
    (s t : Wt_term_m (Fin d) (St_label_m I ω T))

/-- false 为等号，true 为成员；两者均是无附加谓词的源语言公式。 -/
set_predicate Bp_template_d / bp_template_m (v:assign[(d+1)]) bound in N at_stage 0 using I :=
  ⟪if member then st_term_mem_native_sat_l[ω,T,s,t] (selectₛ(v, fun i : Fin d => i.castSucc),v[⌜Fin.last d⌝ₛ])
    else st_term_eq_native_sat_l[ω,T,s,t] (selectₛ(v, fun i : Fin d => i.castSucc),v[⌜Fin.last d⌝ₛ])⟫

end

theorem bp_template_closed_l {ω T : M.Domain} {d : Nat} (member : Bool)
    (s t : Wt_term_m (Fin d) (St_label_m I ω T)) : (bp_template_m I member s t).FreeClosed := by
  cases member
  · exact st_term_eq_closed_l I s t _ _ (fun _ => rfl) rfl
  · exact st_term_mem_closed_l I s t _ _ (fun _ => rfl) rfl

/-- 实际规范化、真实编译以及 D 成员共同定义原子；这里没有求值关系。 -/
noncomputable def Bp_atom_on_d (ω B κ T : M.Domain) (P : M.Domain → Prop) (member : Bool)
    (s t : Bp_term_m I ω B κ T) : Prop :=
  ∃ (b : List {x // M.mem x κ}) (r : List {x // M.mem x B}),
  ∃ s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T),
    b.Pairwise (fun x y => M.mem x.val y.val) ∧
    (∀ x, x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support) ∧
    r = s.base_support ++ t.base_support ∧
    wt_parameters_expand_l b r s₀ = s ∧ wt_parameters_expand_l b r t₀ = t ∧
    ∃ N p a l F k, ∃ v : Fin (b.length + r.length + 1) → M.Domain, ∃ j,
      Num_d b.length N ∧ Wt_seq_d I (fun i => (r.get i).val) p ∧
      Sformula_d I ω a l F k ∧ (∀ i, Num_d i.val (v i)) ∧
      Scompile_d I ω l F k v (bp_template_m I member s₀ t₀) ∧
      Mc_task_d I j a N p ∧ P j

noncomputable abbrev Bp_atom_d (ω B κ T D : M.Domain) :=
  Bp_atom_on_d I ω B κ T (fun j => M.mem j D)

/-- 在同一代码坐标上替换外层蓝图成员读法，项和任务均保持原样。 -/
theorem bp_atom_on_congr_l {ω B κ T : M.Domain} {P Q : M.Domain → Prop} {m : Bool}
    {s t : Bp_term_m I ω B κ T} (eq : ∀ j, P j ↔ Q j) :
    Bp_atom_on_d I ω B κ T P m s t ↔ Bp_atom_on_d I ω B κ T Q m s t := by
  have same : P = Q := funext (fun j => propext (eq j))
  rw [same]

noncomputable abbrev Bp_eq_d (ω B κ T D : M.Domain) (s t : Bp_term_m I ω B κ T) := Bp_atom_d I ω B κ T D false s t
noncomputable abbrev Bp_mem_d (ω B κ T D : M.Domain) (s t : Bp_term_m I ω B κ T) := Bp_atom_d I ω B κ T D true s t

private theorem bp_realize_expand_l {ω B κ T : M.Domain}
    (b : List {x // M.mem x κ}) (r : List {x // M.mem x B})
    (t : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T)) :
    St_realize_m I (wt_parameters_expand_l b r t) = wt_parameters_expand_l b r (St_realize_m I t) := by
  induction t with
  | gen a => rfl
  | app l n t ih => exact congrArg (Wt_term_m.app l.entry n) (funext ih)

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω κ c X R B u H J D Cw Sw T Dw K Cf Q S P Tf A Ff : M.Domain}
variable (hω : M.IsOmega ω) (hκ : M.IsOrdinal κ)
variable (hM : Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c X R)
variable (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X) (hu : M.mem u X)
variable (hK : Wsk_d (kp_pair_l (ZF.modelsKP hZF)) ω c X u Cw Sw T Dw K)
variable (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) hM.2.1))
variable (family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u Cf Q S P Tf J A Ff)
variable (blueprint : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H J D)
variable (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H)
include hω hκ hM hκX hBX hu hK ext blueprint ind

omit hκ blueprint ind in
/-- 规范槽位上的源原子直接读取实际项值。 -/
theorem bp_template_value_l (member : Bool) (s t : Bp_term_m I ω B κ T)
    (b : List {x // M.mem x κ}) (r : List {x // M.mem x B})
    (s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
    (es : wt_parameters_expand_l b r s₀ = s) (et : wt_parameters_expand_l b r t₀ = t)
    {x y : M.Domain} (hx : Wt_eval_d I K bp_seed_l (St_realize_m I s) x)
    (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    Definitional.Semantics.satisfies Semantics.interpretation
      (pr_env_l I (R := R) hM.2.1 (fun i => (b.get i).val) (fun i => (r.get i).val) u
        (fun i => hκX (b.get i).val (b.get i).property)
        (fun i => hBX (r.get i).val (r.get i).property) hu) (bp_template_m I member s₀ t₀) ↔
      if member then M.PairMember I x y R else x = y := by
  let ρ := pr_env_l I (R := R) hM.2.1 (fun i => (b.get i).val) (fun i => (r.get i).val) u
    (fun i => hκX (b.get i).val (b.get i).property)
    (fun i => hBX (r.get i).val (r.get i).property) hu
  change Definitional.Semantics.satisfies Semantics.interpretation ρ (bp_template_m I member s₀ t₀) ↔ _
  have normalized (z : Bp_term_m I ω B κ T)
      (z₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
      (ez : wt_parameters_expand_l b r z₀ = z) {w : M.Domain}
      (hw : Wt_eval_d I K bp_seed_l (St_realize_m I z) w) :
      Wt_eval_d I K (fun i => bp_seed_l (wt_parameter_gen_l b r i)) (St_realize_m I z₀) w := by
    apply (wt_parameters_eval_l I hZF.1 hK.graph.1 b r bp_seed_l (St_realize_m I z₀) w).mp
    rw [← bp_realize_expand_l I b r z₀, ez]
    exact hw
  have coords : (fun i : Fin (b.length + r.length) =>
      (((.bound i.castSucc : Term (b.length + r.length + 1)).eval ρ)).val) =
      (fun i => bp_seed_l (wt_parameter_gen_l b r i)) := by
    funext i
    change Pr_values_l (fun i => (b.get i).val) (fun i => (r.get i).val) u i.castSucc = _
    simp only [Pr_values_l, Fin.lastCases_castSucc]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [wt_parameter_gen_l, Fin.addCases_left, bp_seed_l, Sum.elim_inr]
    · simp only [wt_parameter_gen_l, Fin.addCases_right, bp_seed_l, Sum.elim_inl]
  have hz : (.bound (Fin.last (b.length + r.length)) : Term (b.length + r.length + 1)).eval ρ =
      (⟨u, hu⟩ : (smdl_structure_l I (R := R) hM.2.1).Domain) := by
    apply Subtype.ext
    change Pr_values_l (fun i => (b.get i).val) (fun i => (r.get i).val) u (Fin.last _) = u
    exact Fin.lastCases_last
  have hx₀ := coords.symm ▸ normalized s s₀ es hx
  have hy₀ := coords.symm ▸ normalized t t₀ et hy
  cases member
  · exact st_term_eq_sat_l I hZF hω hM ⟨u, hu⟩ hK ext s₀ t₀ ρ _ _ hz hx₀ hy₀
  · exact st_term_mem_sat_l I hZF hω hM ⟨u, hu⟩ hK ext s₀ t₀ ρ _ _ hz hx₀ hy₀

/-- 固定规范化与编译见证后，任务的真值由一张实际递增元组精确读取。 -/
private theorem bp_code_read_l (member : Bool) (s t : Bp_term_m I ω B κ T)
    (b : List {x // M.mem x κ}) (r : List {x // M.mem x B})
    (s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
    (inc : b.Pairwise (fun x y => M.mem x.val y.val)) (inside : ∀ a, a ∈ b → M.mem a.val H)
    (es : wt_parameters_expand_l b r s₀ = s) (et : wt_parameters_expand_l b r t₀ = t)
    {N p a l F k j x y : M.Domain} (v : Fin (b.length + r.length + 1) → M.Domain)
    (hN : Num_d b.length N) (hp : Wt_seq_d I (fun i => (r.get i).val) p)
    (ha : Sformula_d I ω a l F k) (hv : ∀ i, Num_d i.val (v i))
    (compile : Scompile_d I ω l F k v (bp_template_m I member s₀ t₀))
    (task : Mc_task_d I j a N p) (hj : M.mem j J)
    (hx : Wt_eval_d I K bp_seed_l (St_realize_m I s) x)
    (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    M.mem j D ↔ if member then M.PairMember I x y R else x = y := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨N', q, hN', hq, _, increasing⟩ := wt_support_sequence_l I hKP hω hκ b inc
  have eq := num_unique_l hZF.1 hN' hN
  subst N'
  have fq := hq.function_l I hKP hN (fun i => inside (b.get i) (List.get_mem b i))
  obtain_dep ⟨m, hm⟩ := num_exists_l hKP r.length
  have fp := hp.function_l I hKP hm (fun i => (r.get i).property)
  have read := blueprint.read_l I ind hj task ha (num_mem_l hZF.1 hω hN)
    (num_mem_l hZF.1 hω hm) (fn0_of_function_l hKP fp) (fn0_of_function_l hKP fq) increasing
  have ax i := hκX (b.get i).val (b.get i).property
  have br i := (r.get i).property
  have truth := pr_compile_read_l I hZF hω hM (bp_template_m I member s₀ t₀) v ha hv compile
    (fun i => (b.get i).val) (fun i => (r.get i).val) hN hq hp ax br hBX hu
  exact read.trans (truth.trans (bp_template_value_l hZF hω hM hκX hBX hu hK ext member s t b r s₀ t₀ es et hx hy))

include family

/-- 固定一个项的全部支撑后，只编译一次成员公式。第一个实参数槽为输入，
    其后的实参数、不可分辨元数和编译码对所有输入保持固定。 -/
theorem bp_real_member_query_l (t : Bp_term_m I ω B κ T) (ht : Bp_supported_d I H t)
    {y : M.Domain} (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    ∃ (a n : M.Domain) (r : List {x // M.mem x B}), M.mem n ω ∧
      ∀ x (hx : M.mem x B), ∃ p j,
        Wt_seq_d I (fun i => ((⟨x,hx⟩ :: r).get i).val) p ∧
        Mc_task_d I j a n p ∧ M.mem j J ∧ (M.mem j D ↔ M.PairMember I x y R) := by
  let kp := ZF.modelsKP hZF
  obtain_dep ⟨b,inc,cover⟩ := wt_ordinal_sort_l hZF.1 hκ t.ord_support
  let r := t.base_support
  obtain ⟨t₀,et⟩ := wt_parameters_reindex_l b r t (fun i hi => (cover i).mpr hi) (fun _ h => h)
  obtain ⟨t₁,lift⟩ := wt_parameters_cons_l b r t₀
  let s₁ : Wt_term_m (Fin (b.length + (r.length + 1))) (St_label_m I ω T) :=
    .gen (Fin.natAdd b.length (0 : Fin (r.length + 1)))
  obtain_dep ⟨a,l,F,k,v,ha,hv,compile⟩ := source_compile_l I hZF hω
    (bp_template_m I true s₁ t₁) (bp_template_closed_l I true s₁ t₁)
  obtain_dep ⟨n,hn⟩ := num_exists_l kp b.length
  obtain_dep ⟨m,hm⟩ := num_exists_l kp (r.length + 1)
  have nω := num_mem_l hZF.1 hω hn
  refine ⟨a,n,r,nω,fun x hx => ?_⟩
  let q := ⟨x,hx⟩ :: r
  obtain_dep ⟨p,hp⟩ := wt_seq_exists_l I kp (fun i => (q.get i).val)
  have fp := hp.function_l I kp hm (fun i => (q.get i).property)
  obtain_dep ⟨j,hj,task,_⟩ := family.index_l hZF ((family.codes a).mpr ⟨l,F,k,ha⟩)
    nω ((family.params p).mpr ⟨m,num_mem_l hZF.1 hω hm,fp⟩)
  let s : Bp_term_m I ω B κ T := .gen (.inl ⟨x,hx⟩)
  have es : wt_parameters_expand_l b q s₁ = s := by
    simp only [s,s₁,wt_parameters_expand_l,Wt_term_m.subst,wt_parameter_gen_l,Fin.addCases_right]
    rfl
  have inside i (hi : i ∈ b) := ht i ((cover i).mp hi)
  exact_pack ⟨p,j,hp,task,hj,
    bp_code_read_l hZF hω hκ hM hκX hBX hu hK ext blueprint ind true s t b q s₁ t₁ inc
      inside es ((lift ⟨x,hx⟩).trans et) v hn hp ha hv compile task hj rfl hy⟩

/-- 蓝图原子与真实项值原子等价；反向同时构造规范化、编译码和实际任务。 -/
theorem bp_atom_iff_l (member : Bool) (s t : Bp_term_m I ω B κ T)
    (hs : Bp_supported_d I H s) (ht : Bp_supported_d I H t) {x y : M.Domain}
    (hx : Wt_eval_d I K bp_seed_l (St_realize_m I s) x)
    (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    Bp_atom_d I ω B κ T D member s t ↔ if member then M.PairMember I x y R else x = y := by
  have inside (b : List {x // M.mem x κ})
      (cover : ∀ a, a ∈ b ↔ a ∈ s.ord_support ∨ a ∈ t.ord_support) a (ha : a ∈ b) : M.mem a.val H :=
    ((cover a).mp ha).elim (hs a) (ht a)
  constructor
  · rintro ⟨b, r, s₀, t₀, inc, cover, _, es, et, N, p, a, l, F, k, v, j,
      hN, hp, ha, hv, compile, task, hd⟩
    exact (bp_code_read_l hZF hω hκ hM hκX hBX hu hK ext blueprint ind member s t b r s₀ t₀
      inc (inside b cover) es et v hN hp ha hv compile task ((blueprint j).mp hd).1 hx hy).mp hd
  · intro relation
    obtain_dep ⟨b, r, inc, cover, bases, s₀, t₀, es, et⟩ := wt_common_parameters_l hZF.1 hκ s t
    obtain_dep ⟨N, hN⟩ := num_exists_l (ZF.modelsKP hZF) b.length
    obtain_dep ⟨p, hp⟩ := wt_seq_exists_l I (ZF.modelsKP hZF) (fun i => (r.get i).val)
    obtain_dep ⟨a, l, F, k, v, ha, hv, compile⟩ := source_compile_l I hZF hω
      (bp_template_m I member s₀ t₀) (bp_template_closed_l I member s₀ t₀)
    obtain_dep ⟨m, hm⟩ := num_exists_l (ZF.modelsKP hZF) r.length
    have fp := hp.function_l I (ZF.modelsKP hZF) hm (fun i => (r.get i).property)
    obtain_dep ⟨j, hj, task, _⟩ := family.index_l hZF ((family.codes a).mpr ⟨l, F, k, ha⟩)
      (num_mem_l hZF.1 hω hN) ((family.params p).mpr ⟨m, num_mem_l hZF.1 hω hm, fp⟩)
    have hd := (bp_code_read_l hZF hω hκ hM hκX hBX hu hK ext blueprint ind member s t b r s₀ t₀
      inc (inside b cover) es et v hN hp ha hv compile task hj hx hy).mpr relation
    exact_pack ⟨b, r, s₀, t₀, inc, cover, bases, es, et, N, p, a, l, F, k, v, j,
      hN, hp, ha, hv, compile, task, hd⟩

theorem bp_eq_iff_l (s t : Bp_term_m I ω B κ T)
    (hs : Bp_supported_d I H s) (ht : Bp_supported_d I H t) {x y : M.Domain}
    (hx : Wt_eval_d I K bp_seed_l (St_realize_m I s) x)
    (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) : Bp_eq_d I ω B κ T D s t ↔ x = y :=
  bp_atom_iff_l hZF hω hκ hM hκX hBX hu hK ext family blueprint ind false s t hs ht hx hy

theorem bp_mem_iff_l (s t : Bp_term_m I ω B κ T)
    (hs : Bp_supported_d I H s) (ht : Bp_supported_d I H t) {x y : M.Domain}
    (hx : Wt_eval_d I K bp_seed_l (St_realize_m I s) x)
    (hy : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    Bp_mem_d I ω B κ T D s t ↔ M.PairMember I x y R :=
  bp_atom_iff_l hZF hω hκ hM hκX hBX hu hK ext family blueprint ind true s t hs ht hx hy

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

section Source
variable {ω κ α B c X R C S T D K H J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
  (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
  (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H J Δ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B B H)
local_alias "Γ" => Bp_term_m I ω B α T
local_alias "G" => ({x // M.mem x B} ⊕ {x // M.mem x α})

set_option maxHeartbeats 450000 in
include hw ord oa src tr weak BX HX cap family bp ind in
/-- 一次读出任意序数支撑在实际递增赋值上的等号与成员原子。 -/
theorem bl_assigned_l (member : Bool) (s t : Γ)
    (e : G → M.Domain) (bc : ∀ a, e (.inl a) = a.val)
    (good : ∀ a, a ∈ s.ord_support ∨ a ∈ t.ord_support → M.mem (e (.inr a)) H)
    (inc : ∀ a b, (a ∈ s.ord_support ∨ a ∈ t.ord_support) → (b ∈ s.ord_support ∨ b ∈ t.ord_support) →
      M.mem a.val b.val → M.mem (e (.inr a)) (e (.inr b)))
    {x y : M.Domain} (sx : Wt_eval_d I K e (St_realize_m I s) x) (ty : Wt_eval_d I K e (St_realize_m I t) y) :
    Bp_atom_d I ω B α T Δ member s t ↔ if member then M.PairMember I x y R else x = y := by
  let kp := ZF.modelsKP z
  have read (b : List {a // M.mem a α}) (r : List {a // M.mem a B})
      (s₀ t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
      (order : b.Pairwise (fun x y => M.mem x.val y.val))
      (cover : ∀ x, x ∈ b ↔ x ∈ s.ord_support ∨ x ∈ t.ord_support)
      (hs : wt_parameters_expand_l b r s₀ = s) (ht : wt_parameters_expand_l b r t₀ = t)
      {n p q L F h j : M.Domain} (v : Fin (b.length + r.length + 1) → M.Domain)
      (hN : Num_d b.length n) (rp : Wt_seq_d I (fun i => (r.get i).val) p)
      (hq : Sformula_d I ω q L F h) (hv : ∀ i, Num_d i.val (v i))
      (hc : Scompile_d I ω L F h v (bp_template_m I member s₀ t₀))
      (task : Mc_task_d I j q n p) (jJ : M.mem j J) :
      M.mem j Δ ↔ if member then M.PairMember I x y R else x = y := by
    let d := fun i : Fin b.length => e (.inr (b.get i))
    have hh i := good (b.get i) ((cover _).mp (List.get_mem b i))
    have lift i k (ik : i < k) : M.mem (d i) (d k) :=
      inc _ _ ((cover _).mp (List.get_mem b i)) ((cover _).mp (List.get_mem b k))
        ((List.pairwise_iff_getElem.mp order) i.val k.val i.isLt k.isLt ik)
    obtain_dep ⟨n',a,hn',sy,_,ai⟩ := wt_increasing_sequence_l I kp hw ord d (fun i => cap _ (hh i)) lift
    have eq := num_unique_l z.1 hN hn'
    subst n'
    obtain_dep ⟨m,hm⟩ := num_exists_l kp r.length
    have rB i := (r.get i).property
    have dX i := HX _ (hh i)
    have bf := bp.read_l I ind jJ task hq (num_mem_l z.1 hw hN) (num_mem_l z.1 hw hm)
      (fn0_of_function_l kp (rp.function_l I kp hm rB)) (fn0_of_function_l kp (sy.function_l I kp hN hh)) ai
    have truth := pr_compile_read_l I z hw src.1 (bp_template_m I member s₀ t₀) v hq hv hc
      d (fun i => (r.get i).val) hN sy rp dX rB BX weak.point
    let ρ := pr_env_l I (R := R) src.1.2.1 d (fun i => (r.get i).val) B dX
      (fun i => BX _ (rB i)) weak.point
    have coords : (fun i : Fin (b.length + r.length) =>
        (((.bound i.castSucc : Term (b.length + r.length + 1)).eval ρ)).val) = e ∘ wt_parameter_gen_l b r := by
      funext j
      change Pr_values_l d (fun i => (r.get i).val) B j.castSucc = _
      simp only [Pr_values_l,Fin.lastCases_castSucc]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.addCases_left,wt_parameter_gen_l,Function.comp_apply,d]
      · simp only [Fin.addCases_right,wt_parameter_gen_l,Function.comp_apply,bc]
    have default : (.bound (Fin.last (b.length + r.length)) : Term (b.length + r.length + 1)).eval ρ =
        (⟨B,weak.point⟩ : (smdl_structure_l I (R := R) src.1.2.1).Domain) := by
      apply Subtype.ext
      change Pr_values_l d (fun i => (r.get i).val) B (Fin.last _) = _
      exact Fin.lastCases_last
    have val (t : Γ) (t₀ : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
        (eq : wt_parameters_expand_l b r t₀ = t) {x : M.Domain}
        (tx : Wt_eval_d I K e (St_realize_m I t) x) := by
      have tx' : Wt_eval_d I K e (St_realize_m I (wt_parameters_expand_l b r t₀)) x := eq.symm ▸ tx
      exact (st_eval_rename_l I z.1 weak.graph.1 (wt_parameter_gen_l b r) e t₀ x).mp tx'
    have ext := smem_ext_l I src.1 src.2 tr z.1
    refine bf.trans (truth.trans ?_)
    cases member
    · exact st_term_eq_sat_l I z hw src.1 ⟨B,weak.point⟩ weak ext s₀ t₀ ρ _ _ default
        (coords.symm ▸ val s s₀ hs sx) (coords.symm ▸ val t t₀ ht ty)
    · exact st_term_mem_sat_l I z hw src.1 ⟨B,weak.point⟩ weak ext s₀ t₀ ρ _ _ default
        (coords.symm ▸ val s s₀ hs sx) (coords.symm ▸ val t t₀ ht ty)
  constructor
  · rintro ⟨b,r,s₀,t₀,order,cover,_,hs,ht,n,p,q,L,F,h,v,j,hN,rp,hq,hv,hc,task,hd⟩
    exact (read b r s₀ t₀ order cover hs ht v hN rp hq hv hc task ((bp j).mp hd).1).mp hd
  · intro h
    obtain_dep ⟨b,r,order,cover,rs,s₀,t₀,hs,ht⟩ := wt_common_parameters_l z.1 oa s t
    obtain_dep ⟨n,hn⟩ := num_exists_l kp b.length
    obtain_dep ⟨m,hm⟩ := num_exists_l kp r.length
    obtain_dep ⟨p,rp⟩ := wt_seq_exists_l I kp (fun i => (r.get i).val)
    obtain_dep ⟨q,L,F,k,v,hq,hv,hc⟩ := source_compile_l I z hw (bp_template_m I member s₀ t₀)
      (bp_template_closed_l I member s₀ t₀)
    obtain_dep ⟨j,jJ,task,_⟩ := family.index_l z ((family.codes q).mpr ⟨L,F,k,hq⟩)
      (num_mem_l z.1 hw hn) ((family.params p).mpr ⟨m,num_mem_l z.1 hw hm,rp.function_l I kp hm (fun i => (r.get i).property)⟩)
    exact_pack ⟨b,r,s₀,t₀,order,cover,rs,hs,ht,n,p,q,L,F,k,v,j,hn,rp,hq,hv,hc,task,
      (read b r s₀ t₀ order cover hs ht v hn rp hq hv hc task jJ).mpr h⟩

end Source
end YesMetaZFC.SetTheory.Internal
