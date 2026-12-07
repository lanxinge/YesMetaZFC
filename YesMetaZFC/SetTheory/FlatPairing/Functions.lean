import YesMetaZFC.SetTheory.FlatPairing.Rank
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

section _merged_0_Source
/-! # 秩层内部的原平坦配对解释

标签的有界矩阵在传递源之间绝对。配对的存在见证由已经证明的秩闭包回收，
因此原参数自由公式在包含 ω 的秩层内仍解释同一个编码；无需该层满足 KP 或 ZF。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theorem rt_fp_tag_l {X : M.Domain} (hX : M.TransitiveSet X) (nx : Nonempty {x // M.mem x X})
    (hE : Extensional M) (ω x y : (rt_model_l X nx).Domain) (hω : M.IsOmega ω.val) (b : Bool) :
    Fp_tag_d (M := rt_model_l X nx) b ω x y ↔ Fp_tag_d b ω.val x.val y.val := by
  let ρ : Env (rt_model_l X nx) 3 := ⟨Fin.cases y (Fin.cases x (fun _ => ω)), fun _ => ω⟩
  exact (fp_tag0_sat_l (rt_model_ext_l hE hX nx) ρ b (.bound 2) (.bound 1) .newest
    (rt_omega_l hX nx hE ω hω).1).symm.trans
    ((rt_model_delta_l hX nx (fp_tag0_delta_l b (.bound 2) (.bound 1) .newest) ρ).trans
      (fp_tag0_sat_l hE _ _ _ _ _ hω.1))

theorem rt_fp_pair_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ν X : M.Domain} (hV : V_d I ν X) (nx : Nonempty {x // M.mem x X})
    (ω x y p : (rt_model_l X nx).Domain) (hω : M.IsOmega ω.val) :
    Fp_pair_d (M := rt_model_l X nx) ω x y p ↔ Fp_pair_d ω.val x.val y.val p.val := by
  let N := rt_model_l X nx
  have ht := v_transitive_l I hV
  have hων := (v_ordinal_l I hV).transitive ω.val (ZF.v_ordinal_height_l hZF hV (hω.isOrdinal (ZF.modelsKP hZF)) ω.property)
  have tags (b : Bool) (A z : N.Domain) :
      (∃ a : N.Domain, N.mem a A ∧ Fp_tag_d (M := N) b ω a z) ↔
        ∃ a, M.mem a A.val ∧ Fp_tag_d b ω.val a z.val := by
    refine ⟨fun ⟨a, ha, tag⟩ => ⟨a.val, ha, (rt_fp_tag_l ht nx hZF.1 ω a z hω b).mp tag⟩, ?_⟩
    rintro ⟨a, ha, tag⟩
    let a' : N.Domain := ⟨a, ht A.val A.property a ha⟩
    exact ⟨a', ha, (rt_fp_tag_l ht nx hZF.1 ω a' z hω b).mpr tag⟩
  constructor
  · intro pair z
    constructor
    · intro hz
      let z' : N.Domain := ⟨z, ht p.val p.property z hz⟩
      exact (or_congr (tags false x z') (tags true y z')).mp ((pair z').mp hz)
    · intro hz
      have hzX : M.mem z X := by
        rcases hz with ⟨a, ha, tag⟩ | ⟨a, ha, tag⟩
        · exact tag.rank_mem_l I hZF hω hV hων (ht x.val x.property a ha)
        · exact tag.rank_mem_l I hZF hω hV hων (ht y.val y.property a ha)
      let z' : N.Domain := ⟨z, hzX⟩
      exact (pair z').mpr ((or_congr (tags false x z') (tags true y z')).mpr hz)
  · intro pair z
    exact (pair z.val).trans (or_congr (tags false x z).symm (tags true y z).symm)

/-- 原公式量化的内部 ω 唯一等于背景 ω，然后由配对绝对性恢复原编码。 -/
theorem fp_rank_code_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ω ν X : M.Domain} (hω : M.IsOmega ω) (hV : V_d I ν X) (hωX : M.mem ω X)
    (nx : Nonempty {x // M.mem x X}) {d} (ρ : Env (rt_model_l X nx) d) (p x y : Term d) :
    Formula.satisfies ρ (FlatPairing.code p x y) ↔ Fp_pair_d ω (x.eval ρ).val (y.eval ρ).val (p.eval ρ).val := by
  let N := rt_model_l X nx
  have ht := v_transitive_l I hV
  have he := rt_model_ext_l hZF.1 ht nx
  let w : N.Domain := ⟨ω, hωX⟩
  have hw := rt_omega_l ht nx hZF.1 w hω
  simp only [FlatPairing.code, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, fp_pair_sat_l he, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  refine ⟨?_, fun pair => ⟨w, hw, (rt_fp_pair_l I hZF hV nx w (x.eval ρ) (y.eval ρ) (p.eval ρ) hω).mpr pair⟩⟩
  rintro ⟨v, hv, pair⟩
  have eq : v = w := he.eq_of_same_members v w (fun z => ⟨hv.2 w hw.1 z, hw.2 v hv.1 z⟩)
  exact (rt_fp_pair_l I hZF hV nx w (x.eval ρ) (y.eval ρ) (p.eval ρ) hω).mp (eq ▸ pair)

/-- 包含 ω 的实际秩层自动得到原平坦配对解释，不以整个源的模型性作前提。 -/
noncomputable def fp_rank_interpretation_l {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ω ν X : M.Domain} (hω : M.IsOmega ω) (hV : V_d I ν X) (hωX : M.mem ω X) :
    FlatPairing.convention.Interpretation (rt_model_l X ⟨⟨ω, hωX⟩⟩) where
  Codes p x y := Fp_pair_d ω x.val y.val p.val
  realizes := fp_rank_code_l I hZF hω hV hωX ⟨⟨ω, hωX⟩⟩
  total x y := by
    obtain_dep ⟨p, hp⟩ := fp_pair_exists_l (ZF.modelsKP hZF) hω.1 x.val y.val
    have hων := (v_ordinal_l I hV).transitive ω (ZF.v_ordinal_height_l hZF hV (hω.isOrdinal (ZF.modelsKP hZF)) hωX)
    exact ⟨⟨p, hp.rank_mem_l I hZF hω hV hων x.property y.property⟩, hp⟩
  unique := fun hp hq => Subtype.ext (hp.unique_l hZF.1 hq)
  injective := by
    intro p x y u v hp hq
    obtain_dep ⟨hx, hy⟩ := hp.injective_l (ZF.modelsKP hZF) hω.1 (hω.members_areOrdinals (ZF.modelsKP hZF)) hq
    exact ⟨Subtype.ext hx, Subtype.ext hy⟩

end YesMetaZFC.SetTheory.Internal
end _merged_0_Source

section _merged_1_Functions
/-! # 平坦函数图在秩初段中的绝对性

图成员的两个坐标由平坦配对的逆向秩界回收。于是函数性、精确定义域及值域
在实际秩初段内外一致，不对初段额外假设分离、替换或配对公理。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
  {ω ν X : M.Domain} (hω : M.IsOmega ω) (hV : V_d I ν X) (hωX : M.mem ω X)
local_alias "K" => fp_interpretation_l (ZF.models_kpi_l hZF)
local_alias "N" => rt_model_l X (Nonempty.intro (Subtype.mk ω hωX))
local_alias "J" => fp_rank_interpretation_l I hZF hω hV hωX
include hω hV

theorem rt_fp_coordinates_l {a b f : M.Domain} (hf : M.mem f X) (h : M.PairMember K a b f) :
    M.mem a X ∧ M.mem b X := by
  obtain_dep ⟨p, code, hp⟩ := h
  exact ((fp_fixed_l hZF.1 hω).mp code).inverse_rank_l I hZF hω.1 hV
    (v_transitive_l I hV f hf p hp)

theorem rt_fp_entry_l (a b f : (N).Domain) :
    (N).PairMember J a b f ↔ M.PairMember K a.val b.val f.val := by
  constructor
  · rintro ⟨p, code, hp⟩
    exact ⟨p.val, (fp_fixed_l hZF.1 hω).mpr code, hp⟩
  · rintro ⟨p, code, hp⟩
    exact ⟨⟨p, v_transitive_l I hV f.val f.property p hp⟩, (fp_fixed_l hZF.1 hω).mp code, hp⟩

theorem rt_fp_relation_l (R : (N).Domain) : (N).IsSetRelation J R ↔ M.IsSetRelation K R.val := by
  constructor
  · intro h p hp
    obtain_dep ⟨a, b, code⟩ := h ⟨p, v_transitive_l I hV R.val R.property p hp⟩ hp
    exact ⟨a.val, b.val, (fp_fixed_l hZF.1 hω).mpr code⟩
  · intro h p hp
    obtain_dep ⟨a, b, code⟩ := h p.val hp
    have ab := ((fp_fixed_l hZF.1 hω).mp code).inverse_rank_l I hZF hω.1 hV p.property
    exact ⟨⟨a, ab.1⟩, ⟨b, ab.2⟩, (fp_fixed_l hZF.1 hω).mp code⟩

theorem rt_fp_function_l (f : (N).Domain) : (N).IsSetFunction J f ↔ M.IsSetFunction K f.val := by
  have entry := rt_fp_entry_l I hZF hω hV hωX
  constructor
  · rintro ⟨relation, functional⟩
    refine ⟨(rt_fp_relation_l I hZF hω hV hωX f).mp relation, fun a b c hab hac => ?_⟩
    have ab := rt_fp_coordinates_l I hZF hω hV f.property hab
    have ac := rt_fp_coordinates_l I hZF hω hV f.property hac
    exact congrArg Subtype.val (functional ⟨a, ab.1⟩ ⟨b, ab.2⟩ ⟨c, ac.2⟩
      ((entry _ _ f).mpr hab) ((entry _ _ f).mpr hac))
  · rintro ⟨relation, functional⟩
    exact ⟨(rt_fp_relation_l I hZF hω hV hωX f).mpr relation, fun a b c hab hac =>
      Subtype.ext (functional a.val b.val c.val ((entry a b f).mp hab) ((entry a c f).mp hac))⟩

theorem rt_fp_function_from_l (f A B : (N).Domain) :
    (N).IsSetFunctionFromTo J f A B ↔ M.IsSetFunctionFromTo K f.val A.val B.val := by
  have entry := rt_fp_entry_l I hZF hω hV hωX
  have trans := v_transitive_l I hV
  constructor
  · rintro ⟨hf, domain, total⟩
    refine ⟨(rt_fp_function_l I hZF hω hV hωX f).mp hf, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · intro hx
      obtain_dep ⟨y, hxy⟩ := (domain ⟨x, trans A.val A.property x hx⟩).mp hx
      exact ⟨y.val, (entry _ y f).mp hxy⟩
    · rintro ⟨y, hxy⟩
      have xy := rt_fp_coordinates_l I hZF hω hV f.property hxy
      exact (domain ⟨x, xy.1⟩).mpr ⟨⟨y, xy.2⟩, (entry _ _ f).mpr hxy⟩
    · obtain_dep ⟨y, hy, hxy⟩ := total ⟨x, trans A.val A.property x hx⟩ hx
      exact ⟨y.val, hy, (entry _ _ f).mp hxy⟩
  · rintro ⟨hf, domain, total⟩
    refine ⟨(rt_fp_function_l I hZF hω hV hωX f).mpr hf, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · intro hx
      obtain_dep ⟨y, hxy⟩ := (domain x.val).mp hx
      exact ⟨⟨y, (rt_fp_coordinates_l I hZF hω hV f.property hxy).2⟩, (entry _ _ f).mpr hxy⟩
    · rintro ⟨y, hxy⟩
      exact (domain x.val).mpr ⟨y.val, (entry _ _ f).mp hxy⟩
    · obtain_dep ⟨y, hy, hxy⟩ := total x.val hx
      exact ⟨⟨y, trans B.val B.property y hy⟩, hy, (entry _ _ f).mpr hxy⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_Functions
