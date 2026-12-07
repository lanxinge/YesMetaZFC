import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 同一传递坍塌中的精确遗传大小片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem mh_tc_mem_l {θ K x T : M.Domain} (lim : M.IsLimitOrdinal θ) (hK : H_d I θ K)
    (xK : M.mem x K) (tc : Tc_d x T) : M.mem T K := by
  obtain_dep ⟨U,μ,tu,μθ,uμ⟩ := (hK x).mp xK
  exact (tc_unique_l Z.1 tu tc) ▸ (hK U).mpr (ZF.hmem_of_subset_l I Z lim tu.1 (fun _ h => h) μθ uμ)

/-- 最小传递容器可以在源遗传片段中检验，原来的 TC 本身就是内部比较对象。 -/
private theorem mh_tc_absolute_l {θ K : M.Domain} (lim : M.IsLimitOrdinal θ) (hK : H_d I θ K)
    (nK : Nonempty {x // M.mem x K}) {n} (ρ : Env (rt_model_l K nK) n) (x T : Term n) :
    Formula.satisfies ρ (tc_m x T) ↔ Tc_d (x.eval ρ).val (T.eval ρ).val := by
  let tr := ZF.h_transitive_l I Z hK
  let L := rt_model_l K nK
  have ts {n} (η : Env L n) (t : Term n) : Formula.satisfies η (Formula.isTransitive t) ↔
      M.TransitiveSet (t.eval η).val := by
    have h := (rt_model_delta_l tr nK (Formula.isTransitive_delta0 t) η).trans
      (Formula.satisfies_isTransitive_iff (image_env_l Subtype.val η) t)
    simpa only [@eval_image_env_l L M Subtype.val] using h
  have ss {n} (η : Env L n) (s t : Term n) : Formula.satisfies η (Formula.subset s t) ↔
      M.MemberSubset (s.eval η).val (t.eval η).val := by
    have delta : (Formula.subset s t).IsDelta0 := .atom _ _ _
    have h := (rt_model_delta_l tr nK delta η).trans
      (Formula.satisfies_subset_iff (image_env_l Subtype.val η) s t)
    simpa only [@eval_image_env_l L M Subtype.val, Structure.MemberSubset] using h
  simp only [tc_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, ts, ss, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨trT,xT,min⟩
    obtain_dep ⟨U,tu⟩ := ZF.tc_exists_l I Z (x.eval ρ).val
    have uK := mh_tc_mem_l Z lim hK (x.eval ρ).property tu
    let v : L.Domain := ⟨U,uK⟩
    have sub := min v tu.1 tu.2.1
    have eq := Z.1.eq_of_same_members (T.eval ρ).val U fun a => ⟨sub a,tu.2.2 _ trT xT a⟩
    exact eq.symm ▸ tu
  · intro h
    exact ⟨h.1,h.2.1,fun v trV xV => h.2.2 v.val trV xV⟩

/-- 实际 TC 和注入图都属于源片段，所以原 `hmem_m` 在其中精确计算遗传大小。 -/
theorem mh_hmem_absolute_l {ω θ K : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (nK : Nonempty {x // M.mem x K}) {n} (ρ : Env (rt_model_l K nK) n) (χ x : Term n) :
    Formula.satisfies ρ (hmem_m (𝒞 := kpair_convention_l) χ x) ↔ Hmem_d I (χ.eval ρ).val (x.eval ρ).val := by
  let tr := ZF.h_transitive_l I Z hK
  let kp := ZF.modelsKP Z
  let L := rt_model_l K nK
  simp only [hmem_m, Formula.cardinalLessOrEqual, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, mh_tc_absolute_l Z lim hK nK, rt_injection_formula_l tr nK Z.1 (KP.exists_pair kp),
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨T,μ,tc,μχ,g,gi⟩
    exact_pack ⟨T.val,μ.val,tc,μχ,g.val,gi⟩
  · rintro ⟨T,μ,tc,μχ,g,gi⟩
    have tK := mh_tc_mem_l Z lim hK (x.eval ρ).property tc
    have μK := tr (χ.eval ρ).val (χ.eval ρ).property μ μχ
    obtain_dep ⟨P,pr⟩ := ZF.exists_cartesianProduct Z I T μ
    have pK := ZF.h_product_limit_l Z hw lim wθ hK tK μK pr
    have f := fn0_of_function_l kp gi.1
    have gK := ZF.h_subsets_l I Z lim hK pK g (fun p hp => (pr p).mpr (f.1 p hp))
    exact_pack ⟨(⟨T,tK⟩ : L.Domain),⟨μ,μK⟩,tc,μχ,⟨g,gK⟩,gi⟩

/-- 对外层指标以下的 χ，原生 Hχ 的反向读取覆盖背景中的全部遗传小对象。
    这些对象的同一传递闭包和注入图已见证它们属于整个外层遗传片段。 -/
theorem mh_h_absolute_l {ω θ K : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (nK : Nonempty {x // M.mem x K}) {n} (ρ : Env (rt_model_l K nK) n) (χ A : Term n)
    (χθ : M.mem (χ.eval ρ).val θ) :
    Formula.satisfies ρ (h_m (𝒞 := kpair_convention_l) χ A) ↔ H_d I (χ.eval ρ).val (A.eval ρ).val := by
  have tr := ZF.h_transitive_l I Z hK
  simp only [h_m,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    mh_hmem_absolute_l Z hw lim wθ hK nK,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  constructor
  · intro h x
    constructor
    · intro xA
      let y : (rt_model_l K nK).Domain := ⟨x,tr (A.eval ρ).val (A.eval ρ).property x xA⟩
      exact (h y).mp xA
    · intro small
      obtain_dep ⟨T,μ,tc,μχ,count⟩ := small
      have xK := (hK x).mpr ⟨T,μ,tc,lim.1.transitive (χ.eval ρ).val χθ μ μχ,count⟩
      exact (h ⟨x,xK⟩).mpr ⟨T,μ,tc,μχ,count⟩
  · intro h x
    exact h x.val

/-- 遗传片段完整读取其内部序数的正则性。
    双射、共尾图及其值域都由片段中的两个原序数给出的乘积和子集界控制。 -/
theorem mh_h_regular_absolute_l {ω θ K : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (nK : Nonempty {x // M.mem x K}) (χ : (rt_model_l K nK).Domain) :
    Formula.satisfies (⟨fun _ => χ,fun _ => χ⟩ : Env (rt_model_l K nK) 1)
      (Formula.isRegularCardinal kpair_convention_l .newest) ↔ M.IsRegularCardinal I χ.val := by
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hK
  let L := rt_model_l K nK
  let ρ : Env L 1 := ⟨fun _ => χ,fun _ => χ⟩
  have graph {A B f : M.Domain} (aK : M.mem A K) (bK : M.mem B K)
      (fn : M.IsSetFunctionFromTo I f A B) : M.mem f K := by
    obtain_dep ⟨P,p⟩ := KP.kprod_exists_l kp A B
    exact ZF.h_subsets_l I Z lim hK (ZF.h_product_limit_l Z hw lim wθ hK aK bK p) f
      (fun x hx => (p x).mpr ((fn0_of_function_l kp fn).1 x hx))
  have card : Formula.satisfies ρ (Formula.isCardinal kpair_convention_l .newest) ↔
      M.IsCardinal I χ.val := by
    refine ⟨?_,rt_cardinal_formula_l kp tr nK ρ .newest⟩
    simp only [Formula.isCardinal,Formula.equinumerous,Formula.satisfies_conj_iff,
      Formula.satisfies_isOrdinal_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff,Formula.satisfies_exists_iff,
      rt_bijection_formula_l tr nK kp.1 (KP.exists_pair kp),Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken]
    rintro ⟨o,no⟩
    refine ⟨(rt_ordinal_iff_l tr nK kp χ).mp o,fun a aχ h => ?_⟩
    obtain_dep ⟨f,bj⟩ := h
    have aK := tr χ.val χ.property a aχ
    exact no ⟨a,aK⟩ aχ ⟨⟨f,graph aK χ.property bj.1.1⟩,bj⟩
  have cofinal {d} (e : Env L d) (a b : Term d) :
      Formula.satisfies e (Formula.hasCofinalOrdinalSequence kpair_convention_l a b) ↔
        M.HasCofinalOrdinalSequence I (a.eval e).val (b.eval e).val := by
    simp only [Formula.hasCofinalOrdinalSequence,Formula.satisfies_exists_iff,
      rt_cofinal_formula_l kp tr nK,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
    refine ⟨fun ⟨f,cf,_⟩ => ⟨f.val,cf⟩,?_⟩
    rintro ⟨f,cf⟩
    obtain_dep ⟨R,r, _⟩ := cf.2.2.1.2.2
    have rK := ZF.h_subsets_l I Z lim hK (b.eval e).property R (cf.range_isCofinalSubset kp.1 r).2.1
    exact ⟨⟨f,graph (a.eval e).property (b.eval e).property cf.isSetFunctionFromTo⟩,cf,R,rK,r⟩
  change Formula.satisfies ρ _ ↔ _
  simp only [Formula.isRegularCardinal,Formula.isCofinality,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l kp.1 tr nK),Formula.satisfies_mem_iff,
    cofinal,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have o := (card.mp h₁).1
    exact ⟨card.mp h₁,h₂,fun a ha => by
      obtain_dep ⟨f,cf⟩ := ha
      have oa := cf.2.1.1.1.1
      rcases o.trichotomy kp.1 oa (KP.difference_exists_d kp) (KP.intersection_exists_d kp χ.val a) with e | lt | gt
      · exact .inl (kp.1.eq_of_same_members _ _ e)
      · exact .inr lt
      · let y : L.Domain := ⟨a,tr χ.val χ.property a gt⟩
        exact (h₃ y ⟨f,cf⟩).elim
          (fun h => .inl (congrArg Subtype.val h)) Or.inr⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨card.mpr h₁,h₂,fun a ha => (h₃ a.val ha).elim (fun h => .inl (Subtype.ext h)) Or.inr⟩

/-- 大模型的原生遗传片段公式，使用该模型自己的传递闭包、注入图与成员量词。 -/
noncomputable def Mh_hereditary_d {c N R : M.Domain} (src : Smem_d I c N R)
    (χ A : M.Domain) : Prop :=
  ∃ (hχ : M.mem χ N) (hA : M.mem A N),
    Formula.satisfies (⟨Fin.cases ⟨χ,hχ⟩ (fun _ => ⟨A,hA⟩),fun _ => ⟨χ,hχ⟩⟩ :
      Env (smdl_structure_l I (R := R) src.1.2.1) 2) (h_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1))

/-- 原生遗传根的定义沿大模型初等图保持，并精确指向该根的原像边。 -/
theorem mh_hereditary_image_l {ω N c R K d S j χ A χ' A' : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c N R) (dst : Smem_d I d K S)
    (map : Smap_d I ω c d N K j) (χj : Rd_entry_d χ χ' j) (Aj : Rd_entry_d A A' j)
    (h : Mh_hereditary_d Z src χ A) : Mh_hereditary_d Z dst χ' A' := by
  obtain_dep ⟨hχ,hA,root⟩ := h
  refine ⟨map.1.1.output_mem_of_pairMember χj,map.1.1.output_mem_of_pairMember Aj,?_⟩
  exact (smap_source_l I Z hw src.1 dst.1 map (h_m (.bound 0) (.bound 1))
    (h_m_freeClosed _ _ rfl rfl) ⟨Fin.cases ⟨χ,hχ⟩ (fun _ => ⟨A,hA⟩),fun _ => ⟨χ,hχ⟩⟩ _
    (Fin.cases χj (Fin.cases Aj (fun i => i.elim0)))).mp root

/-- 原生遗传定义确定唯一的实际集合。 -/
theorem mh_hereditary_unique_l {N c R χ A B : M.Domain} (model : Smem_d I c N R)
    (kp : (smdl_structure_l I (R := R) model.1.2.1).Models KP)
    (a : Mh_hereditary_d Z model χ A) (b : Mh_hereditary_d Z model χ B) : A = B := by
  obtain_dep ⟨hχ,hA,ha⟩ := a
  obtain_dep ⟨_,hB,hb⟩ := b
  let L := smdl_structure_l I (R := R) model.1.2.1
  let read (x : L.Domain) := h_sat_l (kp_pair_l kp) kp.1
    (⟨Fin.cases ⟨χ,hχ⟩ (fun _ => x),fun _ => ⟨χ,hχ⟩⟩ : Env L 2) (.bound 0) (.bound 1)
  exact congrArg Subtype.val (h_unique_l (kp_pair_l kp) kp.1 ((read ⟨A,hA⟩).mp ha) ((read ⟨B,hB⟩).mp hb))

/-- 大坍塌对 χ 与 Hχ 的实际取值满足原生 H 公式。 -/
theorem mh_hereditary_collapse_l {ω θ K c R N d S j χ C χ' A : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (hC : H_d I χ C) (dst : Smem_d I c K R) (src : Smem_d I d N S)
    (map : Smap_d I ω d c N K j) (hj : Rd_entry_d χ' χ j) (cj : Rd_entry_d A C j) :
    Mh_hereditary_d Z src χ' A := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let η : Env L 2 := ⟨Fin.cases ⟨χ',map.1.1.input_mem_of_pairMember hj⟩ (fun _ => ⟨A,map.1.1.input_mem_of_pairMember cj⟩),
    fun _ => ⟨χ',map.1.1.input_mem_of_pairMember hj⟩⟩
  let u : {x // M.mem x K} := ⟨χ,map.1.1.output_mem_of_pairMember hj⟩
  let v : {x // M.mem x K} := ⟨C,map.1.1.output_mem_of_pairMember cj⟩
  let nK : Nonempty {x // M.mem x K} := ⟨u⟩
  let ρ : Env (rt_model_l K nK) 2 := ⟨Fin.cases u (fun _ => v),fun _ => u⟩
  let φ := h_m (𝒞 := kpair_convention_l) (.bound (0 : Fin 2)) (.bound 1)
  have valid : Formula.satisfies ρ φ := by
    simp only [φ,h_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      mh_hmem_absolute_l Z hw lim wθ hK nK, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    exact fun x => hC x.val
  have graph : ∀ i, Rd_entry_d (η.bound i).val (ρ.bound i).val j :=
    Fin.cases hj (Fin.cases cj (fun i => Fin.elim0 i))
  exact ⟨map.1.1.input_mem_of_pairMember hj,map.1.1.input_mem_of_pairMember cj,
    (smap_source_l I Z hw src.1 dst.1 map φ (h_m_freeClosed _ _ rfl rfl) η ⟨ρ.bound,ρ.free⟩ graph).mpr
      ((smem_formula_l I dst nK φ ρ).mp valid)⟩

/-- 小模型的每个集合在两模型中具有同样的实际子集，因而也具有同样的候选稠密集。 -/
theorem mh_hereditary_subsets_l {ω χ K c R N d S j C A : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ) (hC : H_d I χ C)
    (dst : Smem_d I c K R) (trK : M.TransitiveSet K) (src : Smem_d I d N S) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (cj : Rd_entry_d A C j) :
    ∀ Q, M.mem Q A → ∀ X, M.mem X N → M.MemberSubset X Q → M.mem X A := by
  intro Q hQ X hX sub
  obtain_dep ⟨q,_,qj⟩ := map.1.1.2.2 Q (trN A (map.1.1.input_mem_of_pairMember cj) Q hQ)
  obtain_dep ⟨x,_,xj⟩ := map.1.1.2.2 X hX
  have qc := (map.member_l I Z hw src dst qj cj).mp hQ
  have xq := (map.subset_l Z hw trN trK src dst xj qj).mp sub
  exact (map.member_l I Z hw src dst xj cj).mpr (ZF.h_subsets_l I Z lim hC qc x xq)

end YesMetaZFC.SetTheory.Pmax
