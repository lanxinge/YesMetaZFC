import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Truth

/-! # 任意地面偏序上的矩阵判据与商扩张中的新鲜函数 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InnerModel
universe v

/-- 在扩张 N 中直接检验函数、定义域和所有输出为序数。
前缀遍历扩张中的整个定义域。地面性只按原嵌入关系判断。 -/
defₛ Fresh_l (M : Structure.{u}) (N : Structure.{v}) (I : kpair_convention_l.Interpretation N)
    (old : M.Domain → N.Domain → Prop) (κ : M.Domain) (f : N.Domain) : Prop :=
  ∃ k, old κ k ∧ N.IsSetFunction I f ∧ N.IsDomainOf I k f ∧
    (∀ i y, N.PairMember I i y f → N.IsOrdinal y) ∧
    (∀ a, N.mem a k → ∃ g t, old g t ∧ N.IsRestrictionOf I t f a) ∧
    ¬∃ g, old g f

variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

/-- 固定泛型的谱。用既有的 Gval_d 识别全部地面对象，不外加地面谓词。 -/
defₛ InGeneric_l (z : M.Models ZF) (O : Cond_order_d M B R B) (G : Generic_d M B R B U)
    (κ : M.Domain) : Prop :=
  ∃ f, Fresh_l M (extension_l M z B R B U)
    (kp_pair_l (ZF.modelsKP (preserves_zf_l O z G))) (Gval_d M B R B U) κ f

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 由实际值域的并和“不增加序数”取得旧序数界。 -/
theoremₛ bound_fn_l {f : (E).Domain} (fn : (E).IsSetFunction (K') f)
    (d : (E).IsDomainOf (K') (e κ) f)
    (ord : ∀ i y, (E).PairMember (K') i y f → (E).IsOrdinal y) :
    ∃ X, M.IsOrdinal X ∧ Fn0_d (M := E) (e κ) (e X) f := by
  have ext := W.zf
  letₛ Y := ⟪ranₛ(f)⟫ using K' via fn, d
  obtain ⟨X, x, h⟩ := ordinal_set_ground_bound_l W.cond z W.generic W.chosen e W.checks W.full W.inj
    Y (by
      intro y m
      obtain ⟨i, a⟩ := (hY y).mp m
      exact ord i y a)
  refine ⟨X, x, fn0_of_function_l (ZF.modelsKP W.zf) ⟨fn, d, ?_⟩⟩
  intro i m
  obtain ⟨y, a⟩ := (d i).mp m
  exact ⟨y, h y ((hY y).mpr ⟨i, a⟩), a⟩

theoremₛ fresh_iff_l {f : (E).Domain} :
    Fresh_l M E (K') (Gval_d M B R B U) κ f ↔
    (∃ X, M.IsOrdinal X ∧ Fn0_d (M := E) (e κ) (e X) f) ∧ Cuts_l M (N := E) (K') e κ f := by
  constructor
  · rintro ⟨k, h, fn, d, ord, seg, n⟩
    have eq := (W.ground_iff_l κ k).mp h
    subst k
    refine ⟨W.bound_fn_l fn d ord, ?_, ?_⟩
    · intro i a
      obtain ⟨g, t, u, v⟩ := seg (e i) ((W.member_l κ i).mp a)
      exact ⟨g, ((W.ground_iff_l _ _).mp u).symm ▸ v⟩
    · rintro ⟨g, v⟩
      exact n ⟨g, (W.ground_iff_l _ _).mpr v⟩
  · rintro ⟨⟨X, hX, h⟩, seg, n⟩
    have fn := fn0_function_l (ZF.modelsKP W.zf) h
    refine ⟨e κ, W.ground_l _, fn.1, fn.2.1, ?_, ?_, ?_⟩
    · intro i y v
      have ord := image_ordinal_l (N := E) e W.inj W.full z.1
        (internal_foundation_l W.cond z W.generic) hX
      exact ord.mem (fn.output_mem_of_pairMember v)
    · intro a u
      obtain ⟨i, m, rfl⟩ := (W.full κ a).mp u
      obtain ⟨g, v⟩ := seg i m
      exact ⟨g, e g, W.ground_l g, v⟩
    · rintro ⟨g, v⟩
      exact n ⟨g, (W.ground_iff_l _ _).mp v⟩

/-- 不是仅从矩阵构造特例。任意商扩张中的新鲜函数都产生一个由泛型接受的证书。 -/
theoremₛ spectrum_iff_l (ord : M.IsOrdinal κ) :
    InGeneric_l z W.cond W.generic κ ↔
      ∃ X C q, M.IsOrdinal X ∧ U q ∧ Lv_fresh_d M B κ X C q := by
  constructor
  · rintro ⟨f, h⟩
    obtain ⟨⟨X, m, y⟩, cut⟩ := W.fresh_iff_l.mp h
    obtain ⟨C, p, a⟩ := W.read_l y
    obtain ⟨Q, g, _, v⟩ := (W.cuts_iff_l a ord).mp cut
    exact ⟨X, C, Q, m, g, v⟩
  · rintro ⟨X, C, p, m, v, h⟩
    obtain ⟨f, a⟩ := W.realize_l h.1 v
    exact ⟨f, W.fresh_iff_l.mpr ⟨⟨X, m, a.fn⟩, (W.cuts_iff_l a ord).mpr
      ⟨p, v, sub_refl_l _, h⟩⟩⟩

end World

/-- 只依赖内部包含序和相应的任意泛型，不要求模型可数或外部良基。 -/
theoremₛ generic_iff_l (z : M.Models ZF) (O : Lv_order_d M B R)
    (G : Generic_d M B R B U) (ord : M.IsOrdinal κ) :
    InGeneric_l z (O.cond_l z) G κ ↔ ∃ X C q, M.IsOrdinal X ∧ U q ∧ Lv_fresh_d M B κ X C q := by
  obtain ⟨_, _, W⟩ := world_l z O G
  exact W.spectrum_iff_l ord

end YesMetaZFC.Model.Forcing.Internal.Laver
