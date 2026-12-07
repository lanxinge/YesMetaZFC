import YesMetaZFC.Model.SetTheory.Multiverse.Code
import YesMetaZFC.Model.Forcing.Extension.Choice

/-! # 世界间的集合力迫与类力迫

集合偏序沿用原内部名字商。可定义类偏序的条件域可以是地模型的真类；
名字及其遗传支撑仍是地模型的集合。泛型和值图是观察者中的集合。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {H : Structure.{u}} {I : kpair_convention_l.Interpretation H}

noncomputable def Mv_set_extension_d (M N : Mv_code_m I) (B R z : M.native_l.Domain) (G : H.Domain) : Prop :=
  let U := fun p : M.native_l.Domain => H.mem p.val G
  Generic_d M.native_l B R z U ∧ (∀ p, H.mem p G → H.mem p M.carrier) ∧
    ∃ q, Mv_quotient_d N q (fun t : {t // Name_d M.native_l B t} => t.val.val)
      (Name_eq_d M.native_l B R z U)
      (fun s t => ∃ p, U p ∧ Mem_force_d M.native_l B R z p s.val t.val)

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 偏序的条件类和关系类都可带地模型参数定义；以下约定较小表示较强。 -/
structure Mv_poset_m (M : Mv_code_m I) (ω : H.Domain) where
  carrier : H.Domain
  order : H.Domain
  conditions : M.defines_d ω carrier
  relation : M.defines_rel_d ω order
  nonempty : ∃ p, H.mem p carrier
  bounds : ∀ p q, H.PairMember I p q order → H.mem p carrier ∧ H.mem q carrier
  refl : ∀ p, H.mem p carrier → H.PairMember I p p order
  trans : ∀ p q r, H.PairMember I p q order → H.PairMember I q r order → H.PairMember I p r order

namespace Mv_poset_m
variable {M : Mv_code_m I} {ω : H.Domain} (P : Mv_poset_m M ω)

noncomputable def generic_d (G : H.Domain) : Prop :=
  H.MemberSubset G P.carrier ∧ (∃ p, H.mem p G) ∧
  (∀ p q, H.mem p G → H.PairMember I p q P.order → H.mem q G) ∧
  (∀ p q, H.mem p G → H.mem q G → ∃ r, H.mem r G ∧
    H.PairMember I r p P.order ∧ H.PairMember I r q P.order) ∧
  ∀ D, M.defines_d ω D → H.MemberSubset D P.carrier →
    (∀ p, H.mem p P.carrier → ∃ q, H.mem q D ∧ H.PairMember I q p P.order) →
    ∃ q, H.mem q G ∧ H.mem q D

/-- 遗传支撑中每个名字的条目都是「更低名字，条件」的有序对。 -/
noncomputable def support_d (S : M.native_l.Domain) : Prop :=
  ∀ t, M.native_l.mem t S → ∀ e, M.native_l.mem e t →
    ∃ s p : M.native_l.Domain, KPair_d M.native_l e s p ∧
      M.native_l.mem s S ∧ H.mem p.val P.carrier

noncomputable def name_d (t : M.native_l.Domain) : Prop :=
  ∃ S, M.native_l.mem t S ∧ P.support_d S

/-- j 是地模型的规范副本，v 是全部地名字的值图。局部递归图属于目标世界，
    所以在外部非良基的地模型上也按其内部的名字递归读取。 -/
structure valuation_d (G : H.Domain) (N : Mv_code_m I) (j v : H.Domain) : Prop where
  ext : Extensional N.native_l
  ground : H.IsSetInjectionFromTo I j M.carrier N.carrier
  members : ∀ (a : M.native_l.Domain) (b y : N.native_l.Domain),
    H.PairMember I a.val b.val j →
    (N.native_l.mem y b ↔ ∃ x, M.native_l.mem x a ∧ H.PairMember I x.val y.val j)
  total : ∀ t, P.name_d t → ∃ y : N.native_l.Domain, H.PairMember I t.val y.val v
  unique : ∀ (t : M.native_l.Domain) (x y : N.native_l.Domain),
    H.PairMember I t.val x.val v → H.PairMember I t.val y.val v → x = y
  onto : ∀ y : N.native_l.Domain, ∃ t, P.name_d t ∧ H.PairMember I t.val y.val v
  check : ∀ (p a t : M.native_l.Domain) (y : N.native_l.Domain),
    H.mem p.val G → Check_d M.native_l p a t → H.PairMember I a.val y.val j → H.PairMember I t.val y.val v
  value : ∀ t (x y : N.native_l.Domain), P.name_d t → H.PairMember I t.val x.val v →
    (N.native_l.mem y x ↔ ∃ s p : M.native_l.Domain, Entry_d M.native_l s p t ∧
      H.mem p.val G ∧ H.PairMember I s.val y.val v)
  local_graph : ∀ S, P.support_d S → ∃ f : N.native_l.Domain,
    (∀ a x : N.native_l.Domain, Entry_d N.native_l a x f ↔
      ∃ t, M.native_l.mem t S ∧ H.PairMember I t.val a.val j ∧ H.PairMember I t.val x.val v) ∧
    ∀ e, N.native_l.mem e f → ∃ a x, KPair_d N.native_l e a x

noncomputable def extension_d (G : H.Domain) (N : Mv_code_m I) : Prop :=
  ∃ j v, P.valuation_d G N j v

/-- 在当前背景中，每个泛型都有名字求值，且它的每个扩张呈现都满足 ZFC。 -/
noncomputable def preserves_d : Prop := ∀ G, P.generic_d G →
  (∃ N, P.extension_d G N) ∧ ∀ N, P.extension_d G N → N.zfc_d ω

end Mv_poset_m
end YesMetaZFC.SetTheory.Multiverse
