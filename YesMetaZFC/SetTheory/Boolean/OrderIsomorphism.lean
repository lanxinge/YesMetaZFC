import YesMetaZFC.SetTheory.Boolean.CompleteHom

/-! # 完备布尔代数的实际序同构自动保持全部运算 -/
namespace YesMetaZFC.SetTheory.BooleanZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ Cba_d.order_iso_l {B R z C S w F} (source : Cba_d I B R z)
    (target : Boolean_d I C S w) (bij : M.IsSetBijectionFromTo I F B C)
    (order : ∀ a b x y, M.PairMember I a x F → M.PairMember I b y F →
      (M.PairMember I x y S ↔ M.PairMember I a b R)) : Cbh_d I B R z C S w F := by
  have fn := bij.1.1
  have zero : M.PairMember I z w F := by
    chaseₛ [fn, source.bot_mem] at z as ⟨x,hx,zx⟩
    obtain_dep ⟨a,ha,aw⟩ := bij.2 w target.bot_mem
    have eq := target.order.antisymm x w hx target.bot_mem
      ((order z a x w zx aw).mpr (source.bot_le a ha)) (target.bot_le x hx)
    exact eq ▸ zx
  have meet a b c x y v (ax : M.PairMember I a x F) (by' : M.PairMember I b y F)
      (cv : M.PairMember I c v F) (h : Meet_d I B R a b c) : Meet_d I C S x y v := by
    refine ⟨by chaseₛ,fun d hd => ?_⟩
    obtain_dep ⟨e,he,ed⟩ := bij.2 d hd
    exact (order e c d v ed cv).trans ((h.2 e he).trans
      (and_congr (order e a d x ed ax).symm (order e b d y ed by').symm))
  refine ⟨⟨fn,zero,meet,?_⟩,?_⟩
  · intro a n x y ax ny neg
    refine ⟨by chaseₛ,fun d hd => ?_⟩
    obtain_dep ⟨e,he,ed⟩ := bij.2 d hd
    apply (order e n d y ed ny).trans ((neg.2 e he).trans ?_)
    constructor
    · intro all m hm
      obtainₛ c from source.meet e a he (by chaseₛ)
      chaseₛ [fn, hc.1] at c as ⟨v,_,cv⟩
      have eq := (fillₛ meet via []).unique_l I target.order hm
      balance [eq]
    · intro all c hc
      balance [Iff.mp, order, all, meet] via [fn.2.2 c hc.1]
  · intro A a x sub sup ax
    refine ⟨fun b y hb by' => (order b a y x by' ax).mpr (sup.2.1 b hb),fun d hd upper => ?_⟩
    obtain_dep ⟨e,he,ed⟩ := bij.2 d hd
    apply (order a e x d ax ed).mpr
    apply sup.2.2 e he
    chaseₛ

end YesMetaZFC.SetTheory.BooleanZF
