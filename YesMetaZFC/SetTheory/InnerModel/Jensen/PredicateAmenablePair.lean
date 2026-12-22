import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAppendReading
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTaggedRelations

/-! # 同一载体上的两个可截取谓词

以标号 0 读构造谓词，标号 1 读新增谓词。对任一旧集合，任选一个传递集包住它，
再分别取两份谓词在传递集上的迹，即可在原层中重建混合谓词的截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_marked_d / ra_marked_m (X A B p) in M using e :=
  ⟪(∃ t ∈ X, ra_tag_sat_l[0] (X,p,t) ∧ t ∈ A) ∨
     ∃ t ∈ X, ra_tag_sat_l[1] (X,p,t) ∧ t ∈ B⟫

variable (e : Extensional M) in
set_predicate Ra_pair_pred_d / ra_pair_pred_m (X A B H) in M using e :=
  ⟪∀ p, p ∈ H ↔ p ∈ X ∧ Ra_marked_d(X,A,B,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ ra_pair_pred_l (X A B : M.Domain) : ∃ H, Ra_pair_pred_d X A B H := by
  obtainₛ H,read := ⟪p ∈ X | Ra_marked_d(X,A,B,p)⟫
  exact ⟨H,read⟩

variable (pair : Ra_pair_pred_d X A B H)
include pair

theoremₛ Ra_pair_pred_d.tags_l : ∀ p, M.mem p H → ∃ t, M.mem t X ∧ (Ra_tag_d 0 X p t ∨ Ra_tag_d 1 X p t) := by
  intro p ph
  rcases ((pair p).mp ph).2 with ⟨t,tx,tag,_⟩ | ⟨t,tx,tag,_⟩
  · exact ⟨t,tx,.inl tag⟩
  · exact ⟨t,tx,.inr tag⟩

include Z in
theoremₛ Ra_pair_pred_d.closed_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (amen : Ra_closed_d B X) : Ra_closed_d H X := by
  obtain_dep ⟨D,dc,dx,left,dl⟩ := (ja_value_closed_l K oa lx).tag_l Z oa lx 0
  obtain_dep ⟨E,ec,ex,right,el⟩ := amen.tag_l Z oa lx 1
  apply dc.join_l k ec
  have tr := ja_value_trans_l K lx
  intro w
  constructor
  · intro wh
    have ⟨wx,h⟩ := (pair w).mp wh
    rcases h with ⟨x,xx,tag,xa⟩ | ⟨x,xx,tag,xb⟩
    · exact .inl ((left x xx w wx tag).mpr xa)
    · exact .inr ((right x xx w wx tag).mpr xb)
  · rintro (wd | we)
    · obtain ⟨x,tag⟩ := dl _ wd
      have ⟨_,_,_,code⟩ := tag
      have xx := (code.mem_l M tr (dx _ wd)).2
      exact (pair _).mpr ⟨dx _ wd,.inl ⟨x,xx,tag,(left x xx w (dx _ wd) tag).mp wd⟩⟩
    · obtain ⟨x,tag⟩ := el _ we
      have ⟨_,_,_,code⟩ := tag
      have xx := (code.mem_l M tr (ex _ we)).2
      exact (pair _).mpr ⟨ex _ we,.inr ⟨x,xx,tag,(right x xx w (ex _ we) tag).mp we⟩⟩

include Z in
theoremₛ Ra_pair_pred_d.level_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (out : ¬ M.mem θ X) (app : Ra_append_d X H θ P) : Ja_value_d P α X := by
  have cl := (ja_value_closed_l K oa lx).1
  refine ja_value_congr_l K oa lx ?_
  intro x xx
  rw [app.old_l (ja_value_trans_l K lx) out xx]
  constructor
  · intro xa
    obtain_dep ⟨p,px,tag⟩ := cl.tag_l k 0 xx
    exact ⟨p,(pair p).mpr ⟨px,.inl ⟨x,xx,tag,xa⟩⟩,tag⟩
  · rintro ⟨p,ph,tag⟩
    rcases ((pair p).mp ph).2 with ⟨_,_,code,h⟩ | ⟨_,_,code,_⟩
    · exact (code.unique_l k tag).2 ▸ h
    · cases (tag.unique_l k code).1

include Z in
theoremₛ Ra_pair_pred_d.right_l (oa : M.IsOrdinal α) (ly : Ja_value_d P α Y)
    (xy : M.mem X Y) (hy : M.mem H Y) (cl : Rd_closed_d X) (bx : M.MemberSubset B X) : M.mem B Y := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (ra_tag_m 1 (.bound 3) .newest (.bound 1))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) }
  let η : Env M 2 := ⟨Fin.cases H (fun _ => X),fun _ => X⟩
  have sat x : φ.toUnarySchema.denote η x ↔ ∃ p, M.mem p H ∧ Ra_tag_d 1 X p x := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,ra_tag_sat_l Z.1]
    rfl
  obtain_dep ⟨T,ty,read⟩ := ja_separation_l Z oa ly xy φ η (Fin.cases hy (fun _ => xy))
  have eq : B = T := by
    refine Z.1.eq_of_same_members B T fun x => Iff.trans ?_ (read x).symm
    constructor
    · intro xb
      obtain_dep ⟨p,px,tag⟩ := cl.tag_l k 1 (bx x xb)
      exact ⟨bx x xb,(sat x).mpr ⟨p,(pair p).mpr ⟨px,.inr ⟨x,bx _ xb,tag,xb⟩⟩,tag⟩⟩
    · rintro ⟨_,yes⟩
      obtain_dep ⟨p,ph,tag⟩ := (sat x).mp yes
      rcases ((pair p).mp ph).2 with ⟨_,_,code,_⟩ | ⟨_,_,code,h⟩
      · cases (code.unique_l k tag).1
      · exact (code.unique_l k tag).2 ▸ h
  exact eq.symm ▸ ty

end YesMetaZFC.SetTheory.InnerModel
