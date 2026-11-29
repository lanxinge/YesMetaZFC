import YesMetaZFC.SetTheory.Pmax.Iteration.PrecipitousImage
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationPair

/-! # 共同幂集与代表闭性推出截面的 precipitousness 转移 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 在 KP 内把原图与差集上的常值图并起来，随后由子集闭性取回原图。 -/
private theorem il_pad_function_l (kp : M.Models KP) {w k D F : M.Domain}
    (sub : M.MemberSubset w k) (wd : M.mem w D) (fn : Fn0_d w D F) :
    ∃ G, Fn0_d k D G ∧ M.MemberSubset F G := by
  obtain ⟨A,da⟩ := KP.difference_exists_d kp w k
  obtain ⟨W,sw⟩ := KP.exists_singleton kp w
  obtain ⟨C,prod⟩ := KP.kprod_exists_l kp A W
  obtain ⟨G,uni⟩ := KP.exists_unionOfTwo kp F C
  have inc : M.MemberSubset F G := fun p h => (uni p).mpr (.inl h)
  have law x y : Rd_entry_d x y G ↔ Rd_entry_d x y F ∨ M.mem x k ∧ ¬ M.mem x w ∧ y = w := by
    constructor
    · rintro ⟨p,xy,hp⟩
      rcases (uni p).mp hp with h | h
      · exact .inl ⟨p,xy,h⟩
      · obtain ⟨a,ha,b,hb,ab⟩ := (prod p).mp h
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ab
        exact .inr ⟨((da x).mp ha).1,((da x).mp ha).2,(sw y).mp hb⟩
    · rintro (⟨p,xy,hp⟩ | ⟨xk,xw,eq⟩)
      · exact ⟨p,xy,inc p hp⟩
      · subst y
        obtain ⟨p,xw'⟩ := (kp_pair_l kp).total x w
        exact ⟨p,xw',(uni p).mpr (.inr ((prod p).mpr ⟨x,(da x).mpr ⟨xk,xw⟩,w,(sw w).mpr rfl,xw'⟩))⟩
  refine ⟨G,⟨?_,?_,?_⟩,inc⟩
  · intro p hp
    rcases (uni p).mp hp with h | h
    · obtain ⟨x,xw,y,yd,xy⟩ := fn.1 p h
      exact ⟨x,sub x xw,y,yd,xy⟩
    · obtain ⟨x,xa,y,yw,xy⟩ := (prod p).mp h
      exact ⟨x,((da x).mp xa).1,y,((sw y).mp yw).symm ▸ wd,xy⟩
  · intro x xk
    by_cases xw : M.mem x w
    · obtain ⟨y,yd,xy⟩ := fn.2.1 x xw
      exact ⟨y,yd,(law x y).mpr (.inl xy)⟩
    · exact ⟨w,wd,(law x w).mpr (.inr ⟨xk,xw,rfl⟩)⟩
  · intro x _ a ad b bd xa xb
    rcases (law x a).mp xa with xa | ⟨_,xw,ea⟩
    · have xw := (fn.bound_l xa).1
      exact ((law x b).mp xb).elim (fun h => fn.2.2 x xw a ad b bd xa h) (fun h => (h.2.1 xw).elim)
    · exact ((law x b).mp xb).elim (fun h => (xw (fn.bound_l h).1).elim) (fun h => ea.trans h.2.2.symm)

variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一实际成员截面的内部 precipitousness 等价。只消费 KP、已有预算和 ω 包含于 κ。 -/
theorem il_cut_precipitous_l {c N R d D S m ω κ J P : M.Domain}
    (s : Ssub_d I c d N R D S) (mN : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (wD : M.mem ω D) (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) s.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) s.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) s.source.2.1)
      ⟨κ,s.subset κ kD⟩ ⟨m,mN⟩ ⟨P,pN⟩) :
    let L := smdl_structure_l I (R := S) s.target.2.1
    let K := smdl_structure_l I (R := R) s.source.2.1
    let e := il_cut_map_l Z s
    let w : L.Domain := ⟨ω,wD⟩
    let k : L.Domain := ⟨κ,kD⟩
    let j : L.Domain := ⟨J,jD⟩
    L.IsOmega w → L.MemberSubset w k →
      (Id_precipitous_d w k j ↔ Id_precipitous_d (M := K) (e w) (e k) (e j)) := by
  dsimp only
  let L := smdl_structure_l I (R := S) s.target.2.1
  let K := smdl_structure_l I (R := R) s.source.2.1
  let e := il_cut_map_l Z s
  let w : L.Domain := ⟨ω,wD⟩
  let k : L.Domain := ⟨κ,kD⟩
  let j : L.Domain := ⟨J,jD⟩
  let m₀ : K.Domain := ⟨m,mN⟩
  let p : L.Domain := ⟨P,(cut P).mpr budget.2.2.1⟩
  intro hw wk
  have ei := il_cut_map_inj_l Z s
  have full := il_cut_map_full_l Z s mN cut budget.1
  have range (x : K.Domain) : K.mem x m₀ ↔ ∃ a : L.Domain, e a = x :=
    ⟨fun h => ⟨⟨x.val,(cut x.val).mpr h⟩,Subtype.ext rfl⟩,
      fun ⟨a,eq⟩ => eq ▸ (cut a.val).mp a.property⟩
  apply il_precipitous_image_l kpD.1 (KP.exists_pair kpD) kpN.1 e ei full hw
    (k := k) (j := j) (p := p) (d := m₀) budget.2.2.2.1
    (budget.1 _ budget.2.2.1) (budget.2.2.2.2.1 (e p) budget.2.2.1)
  intro F fn
  have wP : K.mem (e w) m₀ := (cut ω).mp wD
  obtain ⟨G,fg,sub⟩ := il_pad_function_l kpN ((image_subset_iff_l e ei full).mpr wk) wP fn
  have gM := budget.2.2.2.2.2 G fg
  exact (range F).mp (budget.2.2.2.2.1 G gM F sub)

end YesMetaZFC.SetTheory.Pmax
