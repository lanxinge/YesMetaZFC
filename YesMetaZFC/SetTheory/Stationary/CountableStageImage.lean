import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.SetTheory.Stationary.CountableTowerFactor

/-! # 扩张内部的低塔有界代表像

低分量是同一个实际上方商中的精确代表像：仅保留定义域属于指定低塔的地面图。
载体由扩张内分离产生，成员方程逐项识别原低塔商，过渡映射随后成为这些像间的包含。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

noncomputable def Fe_stage_d (V A q Q B : E.Domain) : Prop := ∀ x, E.mem x B ↔
  ∃ f, E.mem f A ∧ Rd_entry_d f x q ∧ ∃ a, E.mem a Q ∧ Fn0_d a V f

set_predicate fe_stage_native_d / fe_stage_m (V A q Q B) in M satisfies fe_stage_native_sat_l :=
  ⟪∀ x, x ∈ B ↔ (∃ f ∈ A, rd_entry0_sat_l(f, x, q) ∧
    (∃ a ∈ Q, fn0_sat_l(a, V, f)))⟫

theorem fe_stage_sat_l (hE : Extensional E) {n} (ρ : Env E n) (V A q Q B : Term n) :
    Formula.satisfies ρ (fe_stage_m V A q Q B) ↔
      Fe_stage_d (V.eval ρ) (A.eval ρ) (q.eval ρ) (Q.eval ρ) (B.eval ρ) := by
  simp only [fe_stage_m,Fe_stage_d,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    rd_entry0_sat_l hE,fn0_sat_l hE,Definitional.Term.eval_weaken]
  rfl

theorem fe_stage_exists_l (hE : E.Models ZF) {A C q : E.Domain} (fn : Fn0_d A C q) (V Q : E.Domain) :
    ∃ B, Fe_stage_d V A q Q B := by
  let φ : UnarySchema 4 := { code := closedₛ Formula.existsMem (.bound 1) (.conj
    (rd_entry0_m .newest (.bound 1) (.bound 3))
    (Formula.existsMem (.bound 4) (fn0_m .newest (.bound 6) (.bound 1)))) }
  let ρ : Env E 4 := ⟨fun i => [A,q,Q,V].get i,fun _ => A⟩
  have sat x : φ.denote ρ x ↔ ∃ f, E.mem f A ∧ Rd_entry_d f x q ∧ ∃ a, E.mem a Q ∧ Fn0_d a V f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l hE.1,fn0_sat_l hE.1]; rfl
  obtain ⟨B,sep⟩ := ZF.separation_exists_d hE φ ρ C
  exact ⟨B,fun x => (sep x).trans ((and_congr_right fun _ => sat x).trans
    ⟨And.right,fun h => ⟨h.elim (fun _ h => (fn.bound_l h.2.1).2),h⟩⟩)⟩

theorem Fe_stage_d.subset_l {V A q Q B C : E.Domain} (h : Fe_stage_d V A q Q B) (fn : Fn0_d A C q) :
    E.MemberSubset B C := fun x hx => ((h x).mp hx).elim fun _ h => (fn.bound_l h.2.1).2

theorem Fe_stage_d.mono_l {V A q Q Q' B B' : E.Domain}
    (h : Fe_stage_d V A q Q B) (h' : Fe_stage_d V A q Q' B') (sub : E.MemberSubset Q Q') : E.MemberSubset B B' := by
  intro x hx
  obtain_dep ⟨f,hf,edge,a,ha,fn⟩ := (h x).mp hx
  exact (h' x).mpr ⟨f,hf,edge,a,sub a ha,fn⟩

theorem fe_stage_read_l (hZF : M.Models ZF) (hE : Extensional E)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} {V Q : M.Domain} {A q C L B : E.Domain}
    (quot : Fe_quotient_d hZF (G := G) e V A q C L) (stage : Fe_stage_d (e V) A q (e Q) B) (x : E.Domain) :
    E.mem x B ↔ ∃ r : Ft_rep_m (kp_pair_l (ZF.modelsKP hZF)) G,
      Fe_bounded_d hZF V r ∧ M.mem r.condition Q ∧ Rd_entry_d (e r.graph) x q := by
  constructor
  · intro hx
    obtain_dep ⟨f,hf,edge,a,ha,fn⟩ := (stage x).mp hx
    obtain ⟨r,bounded,rfl⟩ := (quot.representatives f).mp hf
    have same := fn.domain_eq_l hE ((fe_fn_image_l hZF.1 hE e inj full r.condition V r.graph).mp bounded.2)
    exact ⟨r,bounded,(image_member_l e inj full).mp (same ▸ ha),edge⟩
  · rintro ⟨r,bounded,hr,edge⟩
    exact (stage x).mpr ⟨e r.graph,(quot.representatives _).mpr ⟨r,bounded,rfl⟩,edge,e r.condition,
      (image_member_l e inj full).mpr hr,(fe_fn_image_l hZF.1 hE e inj full r.condition V r.graph).mp bounded.2⟩

end YesMetaZFC.SetTheory.Stationary
