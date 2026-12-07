import YesMetaZFC.SetTheory.Descriptive.Analytic.FiniteQueries

/-! # 有限检验的同一份禁止词在成员满像中保持 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

noncomputable def Af_rule.image_m (j : M.Domain → N.Domain) (r : Af_rule M) : Af_rule N where
  arity := r.arity
  parameters := r.parameters
  carrier := j r.carrier
  args := j ∘ r.args
  guard := r.guard
  closed := r.closed
  bounded := r.bounded
  queries := r.queries

theorem Af_rule.reject_image_l (ext : Extensional M) (ent : Extensional N)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    (r : Af_rule M) (s : M.Domain) : r.reject_d s ↔ (r.image_m j).reject_d (j s) := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have read x y : Rd_entry_d x y s ↔ Rd_entry_d (j x) (j y) (j s) := by
    let ρ : Env M 3 := ⟨fun i => [x,y,s].get i,fun _ => s⟩
    exact (rd_entry0_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l j inj full (rd_entry0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
        (rd_entry0_sat_l ent (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)))
  have guard (a : Fin r.arity → M.Domain) :
      Formula.satisfies (⟨Fin.addCases a r.args,fun _ => r.carrier⟩ : Env M _) r.guard ↔
        Formula.satisfies (⟨Fin.addCases (j ∘ a) (j ∘ r.args),fun _ => j r.carrier⟩ : Env N _) r.guard := by
    refine (delta0_image_l j inj full r.bounded _).trans (Formula.closed_env_l r.guard r.closed ?_)
    funext i
    refine Fin.addCases (motive := fun i => j (Fin.addCases a r.args i) =
      Fin.addCases (j ∘ a) (j ∘ r.args) i) (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.addCases_left,Function.comp_apply]
    · simp only [Fin.addCases_right,Function.comp_apply]
  constructor
  · rintro ⟨a,h,g,values⟩
    exact ⟨j ∘ a,fun i => mem.mpr (h i),(guard a).mp g,
      fun q hq => (read (a q.1) (a q.2)).mp (values q hq)⟩
  · rintro ⟨b,h,g,values⟩
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun i => (full r.carrier (b i)).mp (h i))
    have eq : j ∘ a = b := funext fun i => (ha i).2
    subst b
    exact ⟨a,fun i => (ha i).1,(guard a).mpr g,fun q hq => (read (a q.1) (a q.2)).mpr (values q hq)⟩

/-- 任意新增的外部对象不可能成为旧词空间的成员。旧词上的拒绝见证也由成员满性回读。 -/
theorem af_forbidden_spec_image_l (ext : Extensional M) (ent : Extensional N)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {B L : M.Domain} {rules : List (Af_rule M)}
    (spec : ∀ s, M.mem s B ↔ M.mem s L ∧ ∃ r ∈ rules, r.reject_d s) :
    ∀ s, N.mem s (j B) ↔ N.mem s (j L) ∧ ∃ r ∈ rules.map (Af_rule.image_m j), r.reject_d s := by
  have mem {a b} : N.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  intro s
  constructor
  · intro hs
    obtain ⟨w,hw,rfl⟩ := (full B s).mp hs
    obtain_dep ⟨h,r,hr,bad⟩ := (spec w).mp hw
    exact ⟨mem.mpr h,r.image_m j,List.mem_map.mpr ⟨r,hr,rfl⟩,(r.reject_image_l ext ent j inj full w).mp bad⟩
  · rintro ⟨hs,r,hr,bad⟩
    obtain ⟨w,hw,rfl⟩ := (full L s).mp hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact mem.mpr ((spec w).mpr ⟨hw,t,ht,(t.reject_image_l ext ent j inj full w).mpr bad⟩)

end YesMetaZFC.SetTheory.Descriptive
