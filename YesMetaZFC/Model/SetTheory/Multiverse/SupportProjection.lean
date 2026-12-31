import YesMetaZFC.Model.SetTheory.Multiverse.SupportPower

/-! # 指标投影给出的受限超幂间初等嵌入 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace.SupportSystem_l
open Definitional.Project
universe u
variable {I K : Type} {S : SupportSystem_l I} {R : SupportSystem_l K}
  {D : Filter I} {V : Filter K} {M : Structure.{u}}

/-- 只需要投影保持超滤及代表的允许依赖。无需在两种指标上逐一指定商代表。 -/
theoremₛ projection_l (ext : Extensional M) (d : D.IsUltrafilter) (v : V.IsUltrafilter)
    (π : K → I) (law : ∀ P, V.sets (fun x => P (π x)) ↔ D.sets P)
    (support : ∀ f : I → M.Domain, S.Respects_l f → R.Respects_l (fun x => f (π x))) :
    ∃ e : (S.world_l M D).Domain → (R.world_l M V).Domain, Pe_d e ∧
      ∀ (f : I → M.Domain) (h : S.Respects_l f) (g : R.Respects_l (fun x => f (π x))),
        e (S.point_l M D h) = R.point_l M V g := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (S.rep_l M D)
  have ok x : S.Respects_l (f x) := (h x).choose
  let e (x : (S.world_l M D).Domain) := R.point_l M V (support (f x) (ok x))
  have rep x : S.point_l M D (ok x) = x := (h x).choose_spec
  have point (g : I → M.Domain) (t : S.Respects_l g)
      (l : R.Respects_l (fun x => g (π x))) :
      e (S.point_l M D t) = R.point_l M V l := by
    let b := S.point_l M D t
    apply (R.eq_l M V (support (f b) (ok b)) l).mpr
    exact (law (fun i => f b i = g i)).mpr ((S.eq_l M D _ t).mp (rep b))
  refine ⟨e,?_,point⟩
  intro n φ fc ρ
  let σ (i : I) : Env M n := ⟨fun k => f (ρ.bound k) i,fun k => f (ρ.free k) i⟩
  have left k : (ρ.bound k).val = cls_l M D (fun i => (σ i).bound k) :=
    congrArg Subtype.val (rep (ρ.bound k)).symm
  exact (S.los_l M d ext φ fc ρ σ left).trans
    ((law (fun i => Formula.satisfies (σ i) φ)).symm.trans
      (R.los_l M v ext φ fc (image_env_l e ρ) (fun x => σ (π x)) (fun _ => rfl)).symm)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace.SupportSystem_l
