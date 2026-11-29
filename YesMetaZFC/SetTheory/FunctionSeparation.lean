import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 在给定值域界内用分离构造实际函数图 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 有界函数图是实际直积的子集。公式的值域界用于构造图，无需替换。 -/
theorem exists_setFunctionFromTo_sep_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {n} (φ : BinarySchema n) (ρ : Env M n) {X Y : M.Domain}
    (total : ∀ a, M.mem a X → ∃ b, φ.denote ρ a b)
    (unique : ∀ a, M.mem a X → ∀ b c, φ.denote ρ a b → φ.denote ρ a c → b = c)
    (bound : ∀ a b, M.mem a X → φ.denote ρ a b → M.mem b Y) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l kp) F X Y ∧
      ∀ a b, M.PairMember (kp_pair_l kp) a b F ↔ M.mem a X ∧ φ.denote ρ a b := by
  obtain ⟨P,pair⟩ := KP.kprod_exists_l kp X Y
  let e : Fin n → Term (n+3) := fun i => .bound ⟨i.val+3,by omega⟩
  let ψ : UnarySchema n := {
    body := .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
      (binary_pred_m φ e (.bound 1) .newest)))
    freeClosed := by simp -implicitDefEqProofs [e,Definitional.Formula.FreeClosed] }
  have sat p : ψ.denote ρ p ↔ ∃ a b, KPair_d M p a b ∧ φ.denote ρ a b := by
    simp only [ψ,UnarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l kp.1,binary_pred_sat_l]
    cases ρ
    rfl
  obtain ⟨F,hF⟩ := sep ψ ρ P
  have read a b : M.PairMember (kp_pair_l kp) a b F ↔ M.mem a X ∧ φ.denote ρ a b := by
    constructor
    · rintro ⟨p,pab,hp⟩
      obtain ⟨hP,h⟩ := (hF p).mp hp
      obtain ⟨c,cX,d,_,pcd⟩ := (pair p).mp hP
      obtain ⟨a',b',p',hp'⟩ := (sat p).mp h
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pcd pab
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p' pab
      exact ⟨cX,hp'⟩
    · rintro ⟨aX,h⟩
      obtain ⟨p,pab⟩ := (kp_pair_l kp).total a b
      exact ⟨p,pab,(hF p).mpr ⟨(pair p).mpr ⟨a,aX,b,bound a b aX h,pab⟩,(sat p).mpr ⟨a,b,pab,h⟩⟩⟩
  have fn : M.IsSetFunction (kp_pair_l kp) F := by
    refine ⟨fun p hp => ?_,fun a b c ab ac => ?_⟩
    · exact (sat p).mp ((hF p).mp hp).2 |>.imp fun a h => h.imp fun _ => And.left
    · exact unique a ((read a b).mp ab).1 b c ((read a b).mp ab).2 ((read a c).mp ac).2
  have dom a : M.mem a X ↔ ∃ b, M.PairMember (kp_pair_l kp) a b F :=
    ⟨fun ha => (total a ha).imp fun b h => (read a b).mpr ⟨ha,h⟩,
      fun ⟨b,h⟩ => ((read a b).mp h).1⟩
  exact ⟨F,⟨fn,dom,fun a ha => (total a ha).imp fun b h => ⟨bound a b ha h,(read a b).mpr ⟨ha,h⟩⟩⟩,read⟩

end YesMetaZFC.SetTheory
