import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy.Substitution

/-! # 原公式在集合载体上的有界化证书 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project

noncomputable def lr_truth_s (φ : UnarySchema 1) : BinarySchema 1 where
  code := closedₛ[lr_rel_closed_l φ.code.erase φ.code.closed _ _ rfl (Fin.cases rfl (fun _ => rfl))] lr_rel_m φ.code.erase (.bound 2) (Fin.cases .newest (fun _ => .bound 1))

noncomputable def Lr_truth_d {M : Structure} (φ : UnarySchema 1) (X q y : M.Domain) : Prop :=
  (lr_truth_s φ).denote (⟨fun _ => X, fun _ => X⟩ : Env M 1) q y

noncomputable def lr_truth_m {d} (φ : UnarySchema 1) (X q y : Term d) : Formula 1 d :=
  binary_pred_m (lr_truth_s φ) (fun _ => X) q y

@[simp] theorem lr_truth_closed_l {d} (φ : UnarySchema 1) (X q y : Term d)
    (hX : X.freeSupport = []) (hq : q.freeSupport = []) (hy : y.freeSupport = []) :
    (lr_truth_m φ X q y).FreeClosed := binary_pred_closed_l _ _ _ _ (fun _ => hX) hq hy

private theorem pred_delta_l {n d} (φ : BinarySchema n) (hφ : YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ.code.erase)
    (e : Fin n → Term d) (q y : Term d) : (binary_pred_m φ e q y).IsDelta0 := hφ.bind_l _

theorem lr_truth_delta_l {d} (φ : UnarySchema 1) (X q y : Term d) :
    (lr_truth_m φ X q y).IsDelta0 := by
  apply pred_delta_l (lr_truth_s φ) _ _ _ _
  simp only [schema_read, lr_truth_s]
  exact lr_rel_delta_l ..

theorem lr_truth_sat_l {M : Structure} {d} (φ : UnarySchema 1) (ρ : Env M d) (X q y : Term d) :
    Formula.satisfies ρ (lr_truth_m φ X q y) ↔ Lr_truth_d φ (X.eval ρ) (q.eval ρ) (y.eval ρ) :=
  binary_pred_sat_l (lr_truth_s φ) ρ (fun _ => X) q y

/-- 原公式反射到传递载体时，其有界真值就是背景原真值。 -/
theorem lr_truth_reflect_l {M : Structure} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {c X R}
    (hM : Internal.Smdl_d I c X R)
    (hR : ∀ a b, M.PairMember I a b R ↔ M.mem a X ∧ M.mem b X ∧ M.mem a b)
    (ht : M.TransitiveSet X) (φ : UnarySchema 1) (hr : Lr_reflect_d φ.code.erase X)
    {q y} (hq : M.mem q X) (hy : M.mem y X) :
    Lr_truth_d φ X q y ↔ φ.denote (⟨fun _ => q, fun _ => q⟩ : Env M 1) y := by
  let η : Env (Internal.smdl_structure_l I (R := R) hM.2.1) 1 :=
    ⟨fun _ => ⟨q, hq⟩, fun _ => ⟨q, hq⟩⟩
  simp only [Lr_truth_d, BinarySchema.denote_iff, UnarySchema.denote_iff, schema_read, lr_truth_s]
  exact (lr_rel_decode_l I hM hR ht φ.code.erase φ.code.closed (η.push ⟨y, hy⟩)
    (((⟨fun _ => X, fun _ => X⟩ : Env M 1).push q).push y) (.bound 2)
    (Fin.cases .newest (fun _ => .bound 1)) rfl (Fin.cases rfl (fun _ => rfl))).trans
    (lr_model_l I hM hR ht φ.code.erase φ.code.closed hr
      ((⟨fun _ => q, fun _ => q⟩ : Env M 1).push y) (η.push ⟨y, hy⟩)
      (Fin.cases rfl (fun _ => rfl))).symm

end YesMetaZFC.SetTheory
