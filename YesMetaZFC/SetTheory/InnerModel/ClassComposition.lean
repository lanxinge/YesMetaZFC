import YesMetaZFC.SetTheory.InnerModel.TransitiveClass
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute
import YesMetaZFC.SetTheory.InnerModel.RankClass

/-! # 可定义内模型的复合

以有序对保存两层的定义参数，将第二层的定义相对化到第一层。
复合类包含所有序数，故由内部的累积层直接给出背景秩切片。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {P : Structure.{w}}
  {e : N.Domain → M.Domain} {f : P.Domain → N.Domain}
  {Z : M.Models ZF} {W : N.Models ZF}

def Im_class_d (Z : M.Models ZF) (e : N.Domain → M.Domain) : Prop :=
  (∀ a, M.IsOrdinal a → ∃ x, e x = a) ∧ ∃ A χ, Rc_def_d (N := N) Z e A χ

theorem Im_class_d.inner_l (h : Im_class_d (N := N) Z e) : Im_d (M := M) (N := N) e := by
  obtain_dep ⟨ord, _, _, defn⟩ := h
  exact ⟨defn.inj, defn.full, ord⟩

theorem ja_class_l (Z : M.Models ZF) (F : M.Domain) :
    Im_class_d (N := ja_model_l Z F) Z Subtype.val :=
  ⟨fun a oa => ⟨⟨a, ja_member_ordinal_l Z F oa⟩, rfl⟩, F, ja_rank_class_l Z F⟩

theorem Im_class_d.comp_l (h : Im_class_d (N := N) Z e) (g : Im_class_d (N := P) W f)
    (V : P.Models ZF) : Im_class_d (N := P) Z (e ∘ f) := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  let I := kp_pair_l k
  have j := h.inner_l.comp_l g.inner_l l k
  obtain_dep ⟨_, A, χ, a⟩ := h
  obtain_dep ⟨_, B, ψ, b⟩ := g
  obtain_dep ⟨p, pair⟩ := I.total A (e B)
  let w : Fin 2 → Term 4 := Fin.cases (.bound 2) (fun _ => .newest)
  obtain ⟨r, cr, read⟩ := a.relative_l ψ.code.erase ψ.code.closed (.bound 1) w rfl
    (Fin.cases rfl (fun _ => rfl))
  let guard : Formula 1 4 := pred_m χ (fun _ => .bound 1) (.bound 2)
  have cg : guard.FreeClosed := pred_m_freeClosed _ _ _ (fun _ => rfl) rfl
  let θ : UnarySchema 1 := {
    code := closedₛ[⟨by simp -implicitDefEqProofs, cg, cr⟩] .existsE (.existsE
      (.conj (kpair0_m (.bound 3) (.bound 1) .newest) (.conj guard r))) }
  refine ⟨j.ord, p, θ, j.inj, j.full, ?_, ?_⟩
  · intro x
    let ρ : Env M 1 := ⟨fun _ => p, fun _ => p⟩
    let η := ((ρ.push x).push A).push (e B)
    have guard' : Formula.satisfies η guard ↔ ∃ y, e y = x := by
      unfold guard
      rw [pred_anchor_l χ _ _ _ (.bound 1)]
      exact a.member x
    have val y (eq : e y = x) : Formula.satisfies η r ↔ ∃ z, f z = y := by
      let ξ : Env N 1 := ⟨fun _ => B, fun _ => B⟩
      exact (read η (ξ.push y) rfl (Fin.cases eq.symm (fun _ => rfl))).trans
        ((UnarySchema.denote_iff ψ ξ y).symm.trans (b.member y))
    change θ.denote ρ x ↔ _
    simp only [θ, schema_read, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, kpair0_sat_l Z.1]
    constructor
    · rintro ⟨u, v, uv, ok, hr⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M (show KPair_d M p u v from uv) pair
      obtain_dep ⟨y, eq⟩ := guard'.mp ok
      obtain_dep ⟨z, fz⟩ := (val y eq).mp hr
      exact ⟨z, (congrArg e fz).trans eq⟩
    · rintro ⟨z, rfl⟩
      exact ⟨A, e B, pair, guard'.mpr ⟨f z, rfl⟩, (val (f z) rfl).mpr ⟨z, rfl⟩⟩
  · intro α X hx
    have oa := v_ordinal_l I hx
    obtain_dep ⟨d, rfl⟩ := j.ord α oa
    have od := (KP.kp_ord_image_l (ZF.modelsKP V) k (e ∘ f) j.inj j.full).mpr oa
    obtain_dep ⟨Y, hy⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP V)) V od
    exact ⟨Y, rk_image_mem_l V Z (e ∘ f) j.inj j.full hy hx⟩

end YesMetaZFC.SetTheory.InnerModel
