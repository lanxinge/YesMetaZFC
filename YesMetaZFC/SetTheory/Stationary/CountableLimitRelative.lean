import YesMetaZFC.SetTheory.Stationary.CountableLimitIndiscernibles
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition

/-! # 原始低塔极限的相对 Jensen 层在真实扩张中的识别 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u v

variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local notation "I₁" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 相对层级的每个严格低层都在有界模型中实际构造；整个顶层由两边同样的层方程识别。 -/
theorem cr_rank_relative_l (hE : E.Models ZF)
    {e : M.Domain → E.Domain} {q j f D : E.Domain} {b t s X : (N).Domain} {S α : E.Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (rank : V_d I₁ t b) (td : E.TransitiveSet D)
    (nb : Nonempty {p // (N).mem p b}) (nd : Nonempty {x // E.mem x D})
    (zb : (rt_model_l b nb).Models ZF) (zd : (rt_model_l D nd).Models ZF)
    (ps : Cr_rank_copy_d hZFC h e q j f s S) (lev : Relative.Ja_value_d s t X)
    (height : ∀ x, E.mem x D ∧ E.IsOrdinal x ↔ E.mem x α) :
    ∃ Y, Relative.Ja_value_d S α Y ∧ (N).MemberSubset X b ∧
      ∀ x, E.mem x Y ↔ ∃ p, (N).mem p X ∧ Cr_rank_copy_d hZFC h e q j f p x := by
  have tb := v_transitive_l I₁ rank
  let s₀ : (rt_model_l b nb).Domain := ⟨s,(rel.left _).mpr ⟨_,ps⟩⟩
  let S₀ : (rt_model_l D nd).Domain := ⟨S,(rel.right _).mpr ⟨_,ps⟩⟩
  obtain ⟨Y,y⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l hE) α
  have rN := Relative.ja_local_equation_l NZ tb nb zb s₀ (ZF.v_ordinal_subset_l I₁ NZ rank) lev
  have rE := Relative.ja_local_equation_l hE td nd zd S₀ (fun x hx => ((height x).mpr hx).1) y
  have on {p x} (px : Cr_rank_copy_d hZFC h e q j f p x) : (N).mem p t ↔ E.mem x α :=
    ⟨fun ht => (height x).mp ⟨(rel.right _).mpr ⟨_,px⟩,
      (rel.ordinal_l hZFC h (ZF.modelsKP hE) tb td px).mp ((v_ordinal_l I₁ rank).mem ht)⟩,
     fun hx => ZF.v_ordinal_height_l NZ rank
       ((rel.ordinal_l hZFC h (ZF.modelsKP hE) tb td px).mpr ((height x).mpr hx).2) ((rel.left _).mpr ⟨_,px⟩)⟩
  have level {a u : (rt_model_l b nb).Domain} {i v : (rt_model_l D nd).Domain}
      (ai : Cr_rank_copy_d hZFC h e q j f a.val i.val) (uv : Cr_rank_copy_d hZFC h e q j f u.val v.val) :
      Relative.Ja_value_d s₀ a u ↔ Relative.Ja_value_d S₀ i v := by
    let ξ : Env (rt_model_l b nb) 3 := ⟨Fin.cases s₀ (Fin.cases a (fun _ => u)),fun _ => s₀⟩
    let ν : Env (rt_model_l D nd) 3 := ⟨Fin.cases S₀ (Fin.cases i (fun _ => v)),fun _ => S₀⟩
    exact (Relative.ja_value_sat_l ξ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((rel.truth_l hZFC h nb nd _ (Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl)
        ξ ν (Fin.cases ps (Fin.cases ai (fun _ => uv)))).trans
        (Relative.ja_value_sat_l ν (.bound 0) (.bound 1) (.bound 2)))
  have step {a u : (rt_model_l b nb).Domain} {i v : (rt_model_l D nd).Domain}
      (ai : Cr_rank_copy_d hZFC h e q j f a.val i.val) (uv : Cr_rank_copy_d hZFC h e q j f u.val v.val) :
      Jh_step_d a u ↔ Jh_step_d i v := by
    let ξ : Env (rt_model_l b nb) 2 := ⟨Fin.cases a (fun _ => u),fun _ => a⟩
    let ν : Env (rt_model_l D nd) 2 := ⟨Fin.cases i (fun _ => v),fun _ => i⟩
    let φ : Formula 1 2 := binary_pred_m jh_step_s.schema Fin.elim0 (.bound 0) (.bound 1)
    have closed := binary_pred_closed_l jh_step_s.schema (Fin.elim0 : Fin 0 → Term 2) (.bound 0) (.bound 1)
      (fun i => Fin.elim0 i) rfl rfl
    have src := (binary_pred_sat_l jh_step_s.schema ξ Fin.elim0 (.bound 0) (.bound 1)).trans
      (jh_step_sat_l (ZF.modelsKP zb) _ a u)
    have dest := (binary_pred_sat_l jh_step_s.schema ν Fin.elim0 (.bound 0) (.bound 1)).trans
      (jh_step_sat_l (ZF.modelsKP zd) _ i v)
    exact src.symm.trans ((rel.truth_l hZFC h nb nd φ closed ξ ν (Fin.cases ai (fun _ => uv))).trans dest)
  have Xb : (N).MemberSubset X b := by
    intro p hp
    rcases (rN p).mp hp with hs | ⟨_,_,_,T,_,_,ht⟩
    · exact tb s s₀.property p hs
    · exact tb T.val T.property p ht
  refine ⟨Y,y,Xb,fun x => ⟨?_,?_⟩⟩
  · intro hx
    rcases (rE x).mp hx with hs | ⟨i,hi,V,T,lv,st,xt⟩
    · obtain ⟨p,px⟩ := (rel.right _).mp (td S S₀.property x hs)
      exact ⟨p,(rN p).mpr (Or.inl ((rel.compare p s x S px ps).2.mpr hs)),px⟩
    · obtain ⟨a,ai⟩ := (rel.right _).mp i.property
      obtain ⟨U,uv⟩ := (rel.right _).mp V.property
      obtain ⟨W,wt⟩ := (rel.right _).mp T.property
      obtain ⟨p,px⟩ := (rel.right _).mp (td T.val T.property x xt)
      let a₀ : (rt_model_l b nb).Domain := ⟨a,(rel.left _).mpr ⟨_,ai⟩⟩
      let U₀ : (rt_model_l b nb).Domain := ⟨U,(rel.left _).mpr ⟨_,uv⟩⟩
      let W₀ : (rt_model_l b nb).Domain := ⟨W,(rel.left _).mpr ⟨_,wt⟩⟩
      exact ⟨p,(rN p).mpr (Or.inr ⟨a₀,(on ai).mpr hi,U₀,W₀,(level ai uv).mpr lv,(step uv wt).mpr st,
        (rel.compare p W x T.val px wt).2.mpr xt⟩),px⟩
  · rintro ⟨p,hp,px⟩
    rcases (rN p).mp hp with hs | ⟨a,ha,U,W,lv,st,pw⟩
    · exact (rE x).mpr (Or.inl ((rel.compare p s x S px ps).2.mp hs))
    · obtain ⟨i,ai⟩ := (rel.left _).mp a.property
      obtain ⟨V,uv⟩ := (rel.left _).mp U.property
      obtain ⟨T,wt⟩ := (rel.left _).mp W.property
      let i₀ : (rt_model_l D nd).Domain := ⟨i,(rel.right _).mpr ⟨_,ai⟩⟩
      let V₀ : (rt_model_l D nd).Domain := ⟨V,(rel.right _).mpr ⟨_,uv⟩⟩
      let T₀ : (rt_model_l D nd).Domain := ⟨T,(rel.right _).mpr ⟨_,wt⟩⟩
      exact (rE x).mpr (Or.inr ⟨i₀,(on ai).mp ha,V₀,T₀,(level ai uv).mp lv,(step uv wt).mp st,
        (rel.compare p W.val x T px wt).2.mp pw⟩)

end YesMetaZFC.SetTheory.Stationary
