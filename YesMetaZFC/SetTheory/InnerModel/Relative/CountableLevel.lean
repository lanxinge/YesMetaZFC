import YesMetaZFC.SetTheory.InnerModel.Relative.Hierarchy
import YesMetaZFC.Model.SetTheory.Truth.CountableParameters

/-! # 可数传递种子的实际相对层大小 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

private theorem ja_countable_value_l {ω S α D : M.Domain} (hw : M.IsOmega ω) (trS : M.TransitiveSet S) (oα : M.IsOrdinal α)
    (cs : M.CardinalLessOrEqual I S ω) (ca : M.CardinalLessOrEqual I α ω)
    (ψ : S1_binary 1) (lev : ψ.schema.denote (ja_env_l S) α D)
    (unique : ∀ y, ψ.schema.denote (ja_env_l S) α y → D = y) : M.CardinalLessOrEqual I D ω := by
  obtain_dep ⟨t,cert⟩ := (S1_binary.sat_l ψ (ja_env_l S) α D).mp lev
  let v : Fin 4 → M.Domain := fun i => [t,D,α,S].get i
  have slots : ((((ja_env_l S).push α).push D).push t).bound = v :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))
  have old : Formula.satisfies (⟨v,fun _ => ω⟩ : Env M 4) ψ.matrix.code.erase :=
    (Formula.closed_env_l _ ψ.matrix.code.closed slots).mp
      ((UnarySchema.denote_iff ψ.matrix.toUnarySchema _ t).mp cert)
  obtain_dep ⟨U,union⟩ := KP.exists_unionOfTwo K S α
  obtain_dep ⟨P,add⟩ := KP.exists_insert K U S
  obtain_dep ⟨A,add'⟩ := KP.exists_insert K P α
  have incl x (hx : M.mem x U) : M.mem x A := (add' x).mpr (.inl ((add x).mpr (.inl hx)))
  have trA : M.TransitiveSet A := by
    intro x hx y hy
    apply incl y
    rcases (add' x).mp hx with hx | rfl
    · rcases (add x).mp hx with hx | rfl
      · exact (union y).mpr (((union x).mp hx).elim (fun h => .inl (trS x h y hy))
          (fun h => .inr (oα.transitive x h y hy)))
      · exact (union y).mpr (.inl hy)
    · exact (union y).mpr (.inr hy)
  have cnt := ZF.countable_insert_l I Z hw
    (ZF.countable_insert_l I Z hw (ZF.countable_union_two_l I Z hw cs ca union) add) add'
  obtain_dep ⟨F,_,fv⟩ := ZF.finite_params_l I Z hw v
  obtain_dep ⟨p,pair⟩ := KP.exists_pair K A F
  obtain_dep ⟨ν,V,rank,pV⟩ := ZF.v_cover_l I Z p
  have tr := v_transitive_l I rank
  have aV := tr p pV A ((pair A).mpr (.inl rfl))
  have fV := tr p pV F ((pair F).mpr (.inr rfl))
  have vV i := tr F fV (v i) ((fv (v i)).mpr ⟨i,rfl⟩)
  obtain_dep ⟨B,_,w,trB,small,_,inside,fixed,_,_,_,_,compare⟩ := sc_countable_params_l CM hw tr ⟨A,aV⟩ trA cnt
    (tr A aV) v vV
  have hα : w 2 = α := fixed 2 ((add' α).mpr (.inr rfl))
  have hS : w 3 = S := fixed 3 ((add' S).mpr (.inl ((add S).mpr (.inr rfl))))
  have mat := (compare ψ.matrix.code.erase ψ.matrix.code.closed ψ.matrix.delta0).mpr old
  have env : w = ((((ja_env_l S).push α).push (w 1)).push (w 0)).bound := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases hα (Fin.cases hS (fun j => Fin.elim0 j)))) i
  have stage : ψ.schema.denote (ja_env_l S) α (w 1) := (S1_binary.sat_l ψ (ja_env_l S) α (w 1)).mpr ⟨w 0,
    (UnarySchema.denote_iff ψ.matrix.toUnarySchema _ (w 0)).mpr
      ((Formula.closed_env_l _ ψ.matrix.code.closed env).mp mat)⟩
  have eq := unique (w 1) stage
  have sub : M.MemberSubset D B := trB D (eq.symm ▸ inside 1)
  obtain_dep ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I sub
  obtain_dep ⟨g,gg⟩ := small
  exact ZF.exists_compositionInjection Z I ff gg

/-- 传递种子和层号逐点固定。只搬运决定相对层的有界递归证书，输出的唯一性
    将坍塌壳中的层值识别为原层。因此层的可数性不要求层自身满足替换。 -/
theorem ja_countable_l {ω S α D : M.Domain} (hw : M.IsOmega ω) (trS : M.TransitiveSet S) (oα : M.IsOrdinal α)
    (cs : M.CardinalLessOrEqual I S ω) (ca : M.CardinalLessOrEqual I α ω)
    (lev : Ja_value_d S α D) : M.CardinalLessOrEqual I D ω :=
  ja_countable_value_l CM hw trS oα cs ca (rc_value_s ja_op_s) lev
    (fun _ h => ja_value_unique_l S (ZF.models_kpi_l Z) lev h)

end YesMetaZFC.SetTheory.InnerModel.Relative
