import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 按第一份多余标签截取准确理论
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X e S γ f i x y A V n z α η B T W K : M.Domain}

variable (e : Extensional M) in
/-- 每个候选都有一个序数标签。不要求把假条目挑成层内的集合，
也不要求同一候选的标签预先唯一。 -/
set_predicate Rst_labels_d / rst_labels_m (W V f) in M using e :=
  ⟪∀ x ∈ W, ∃ i ∈ V, rd_entry0_sat_l(x,i,f)⟫

theoremₛ rst_labels_delta_l {n} (W V f : Term n) : (rst_labels_m W V f).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 真条目的全部标签都严格早于假条目的标签。若有多余条目，
只在背景模型中取第一个假标签 γ，在给定层内按 γ 作有界分离。 -/
theoremₛ rst_cut_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (wx : M.mem W X) (vx : M.mem V X) (fx : M.mem f X) (ov : M.IsOrdinal V)
    (tags : Rst_labels_d W V f) (sub : M.MemberSubset T W)
    (lt : ∀ x y i z, M.mem x T → M.mem y W → ¬ M.mem y T → M.mem i V → M.mem z V →
      Rd_entry_d x i f → Rd_entry_d y z f → M.mem i z) :
    M.mem T X ∧ (T = W ∨ ∃ γ, M.mem γ V ∧
      ∀ x, M.mem x T ↔ M.mem x W ∧ ∃ i, M.mem i γ ∧ Rd_entry_d x i f) := by
  by_cases equal : T = W
  · exact ⟨equal.symm ▸ wx,.inl equal⟩
  obtainₛ B,read := ⟪z ∈ V | ∃ y ∈ W, y ∉ T ∧ rd_entry0_sat_l(y,z,f)⟫
  have nonempty : ∃ z, M.mem z B := by
    apply Classical.byContradiction
    intro empty
    apply equal
    refine Z.1.eq_of_same_members T W fun x => ⟨sub x,fun xw => ?_⟩
    haveₛ⟨i,iv,xi⟩ := tags x xw
    exact Classical.byContradiction fun no => empty ⟨i,(read i).mpr ⟨iv,x,xw,no,xi⟩⟩
  haveₛ⟨γ,gb,least⟩ := KP.mem_minimal_exists_d k nonempty
  haveₛ⟨gv,y,yw,out,yg⟩ := (read γ).mp gb
  have cut x : M.mem x T ↔ M.mem x W ∧ ∃ i, M.mem i γ ∧ Rd_entry_d x i f := by
    constructor
    · intro xt
      haveₛ⟨i,iv,xi⟩ := tags _ (sub _ xt)
      exact ⟨sub _ xt,i,lt x y i γ xt yw out iv gv xi yg,xi⟩
    rintro ⟨xw,i,ig,xi⟩
    exact Classical.byContradiction fun no =>
      least i ((read i).mpr ⟨ov.transitive _ gv _ ig,x,xw,no,xi⟩) ig
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (x γ f) ⟪∃ i ∈ γ, ⌜rd_entry0_m⌝ₚ(x,i,f)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η := envₛ[γ,f]
  have sat x : φ.toUnarySchema.denote η x ↔ ∃ i, M.mem i γ ∧ Rd_entry_d x i f := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have gx := ja_value_trans_l K lx _ vx _ gv
  haveₛ⟨S,sx,sep⟩ := ja_separation_l Z oa lx wx φ η (by rowₛ)
  have eq := Z.1.eq_of_same_members S T fun x => (sep _).trans ((and_congr Iff.rfl (sat _)).trans (cut x).symm)
  exact ⟨eq ▸ sx,.inr ⟨γ,gv,cut⟩⟩

end YesMetaZFC.SetTheory.InnerModel
