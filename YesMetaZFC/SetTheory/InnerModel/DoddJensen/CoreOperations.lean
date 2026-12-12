import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUniverse

/-! # 核心模型内的有界分离与直积

在 K 中形成实际集合，再把有界公式的满足关系逐参数移回背景。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theorem Dj_core_d.sep_l {A : M.Domain} (a : Dj_core_d k ω A)
    {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (par : ∀ i, Dj_core_d k ω (ρ.bound i)) :
    ∃ Y, Dj_core_d k ω Y ∧ ∀ x, M.mem x Y ↔ M.mem x A ∧ φ.toUnarySchema.denote ρ x := by
  let t : D.Domain := ⟨A, a⟩
  let η : Env D n := ⟨fun i => ⟨ρ.bound i, par i⟩, fun _ => t⟩
  have sat (x : D.Domain) : φ.toUnarySchema.denote η x ↔ φ.toUnarySchema.denote ρ x.val := by
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    exact (delta0_image_l e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z) φ.delta0 (η.push x)).trans
      (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨Y, sep⟩ := KP.separation_exists_d l φ η t
  have read (x : D.Domain) : M.mem x.val Y.val ↔ M.mem x.val A ∧ φ.toUnarySchema.denote ρ x.val :=
    (sep x).trans (and_congr Iff.rfl (sat x))
  exact ⟨Y.val, Y.property, fun x => ⟨fun h => (read ⟨x, Y.property.transitive_l Z h⟩).mp h,
    fun h => (read ⟨x, a.transitive_l Z h.1⟩).mpr h⟩⟩

theorem Dj_core_d.product_l {A B P : M.Domain} (a : Dj_core_d k ω A) (b : Dj_core_d k ω B)
    (prod : M.IsCartesianProduct I P A B) : Dj_core_d k ω P := by
  obtain_dep ⟨Q, p⟩ := KP.kprod_exists_l l ⟨A, a⟩ ⟨B, b⟩
  have q := image_product_l (hEM := l.1) (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
    e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z) p
  have eq : Q.val = P := Z.1.eq_of_same_members _ _ fun x => (q x).trans (prod x).symm
  exact eq ▸ Q.property

variable (kp : M.Models KP) in
/-- K 中基数不超过给定序数的集合，以背景中可读的 K 单射表示。 -/
set_predicate Dj_small_d / dj_core_small_m (ω κ A) in M using (kp_pair_l kp), kp, kp.1 satisfies dj_core_small_sat_l :=
  ⟪Dj_core_d(ω,A) ∧ ∃ f, Dj_core_d(ω,f) ∧ Formula.satisfies_isInjectionFromTo_iff(f,A,κ)⟫

theorem dj_core_small_l {a d : D.Domain}
    (h : D.CardinalLessOrEqual (kp_pair_l l) a d) : Dj_small_d k ω d.val a.val := by
  obtain_dep ⟨f, ff⟩ := h
  exact ⟨a.property, f.val, f.property,
    KP.kp_injection_image_l l k e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z) ff⟩

theorem dj_small_core_l {a d : D.Domain} (h : Dj_small_d k ω d.val a.val) :
    D.CardinalLessOrEqual (kp_pair_l l) a d := by
  obtain_dep ⟨_, f, hf, ff⟩ := h
  let g : D.Domain := ⟨f, hf⟩
  let ρ : Env D 3 := ⟨Fin.cases g (Fin.cases a (fun _ => d)), fun _ => a⟩
  have abs := delta0_image_l e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z)
    (fn0_delta_l (.bound 1) (.bound 2) .newest) ρ
  have fn : Fn0_d a d g := (fn0_sat_l W.1 ρ (.bound 1) (.bound 2) .newest).mp
    (abs.mpr ((fn0_sat_l Z.1 _ _ _ _).mpr (fn0_of_function_l k ff.1)))
  have edge {x y : D.Domain} (xy : Rd_entry_d x y g) : Rd_entry_d x.val y.val f :=
    KP.kp_edge_image_l l k e (fun _ _ h => Subtype.ext h) (dj_core_full_l Z) xy
  exact ⟨g, fn0_function_l l fn, fun x y z xz yz => Subtype.ext (ff.2 x.val y.val z.val (edge xz) (edge yz))⟩

end YesMetaZFC.SetTheory.InnerModel
