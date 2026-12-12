import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderRecursion
import YesMetaZFC.SetTheory.TransitiveClosureImage

/-! # 相对构造类中的种子与规范层

在传递相对模型内运行同一个递归，再以向外保持的证书及其唯一性识别原集合。
因此可以在包含种子的模型内取完整层，而不需要该模型包含外部幂集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v

theorem Jh_value_d.image_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (inj : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {a Y : M.Domain} (h : Jh_value_d a Y) : Jh_value_d (e a) (e Y) := by
  have env : image_env_l e (jh_env_l a) = jh_env_l (e a) := by
    rw [jh_env_l, image_env_l, jh_env_l, Env.mk.injEq]
    exact ⟨funext (fun i => i.elim0), rfl⟩
  have out := (rc_value_s jh_op_s).denote_image_l e inj full (jh_env_l a) (a := a) (Y := Y) h
  rw [env] at out
  exact out

namespace Relative
variable {M : Structure.{u}} (Z : M.Models ZF) {S : M.Domain} (tr : M.TransitiveSet S)

local_alias "K₀" => ZF.models_kpi_l Z
local_alias "Nₛ" => la_model_l S K₀
include Z tr

theorem la_tc_l {x T : M.Domain} (hx : La_d S x) (hT : Tc_d x T) : La_d S T := by
  have Zn := la_model_zf_l S Z tr
  obtain_dep ⟨U, hU⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP Zn)) Zn (⟨x, hx⟩ : Nₛ.Domain)
  have out := hU.image_l (ZF.models_kpi_l Zn) K₀ Subtype.val (fun _ _ h => Subtype.ext h) (la_full_l S K₀ tr)
  exact tc_unique_l Z.1 out hT ▸ U.property

/-- 任何一个传递相对模型都包含由其内部集合重新生成的整个相对类。 -/
theorem la_seed_mono_l {T x : M.Domain} (hT : La_d S T) (hx : La_d T x) : La_d S x := by
  obtain_dep ⟨a, Y, ⟨oa, hy⟩, xy⟩ := hx
  let a₀ : Nₛ.Domain := ⟨a, la_ordinal_l S K₀ tr oa⟩
  obtain_dep ⟨Y₀, hY₀⟩ := ja_value_exists_l (⟨T, hT⟩ : Nₛ.Domain) (ZF.models_kpi_l (la_model_zf_l S Z tr)) a₀
  have out := ja_value_image_l Subtype.val (fun _ _ h => Subtype.ext h) (la_full_l S K₀ tr) hY₀
  have he := ja_value_unique_l T K₀ out hy
  exact la_transitive_l S K₀ tr (he ▸ Y₀.property) xy

theorem la_of_l_l {x : M.Domain} (hx : L_d x) : La_d S x := by
  obtain_dep ⟨a, Y, ⟨oa, hy⟩, xy⟩ := hx
  let a₀ : Nₛ.Domain := ⟨a, la_ordinal_l S K₀ tr oa⟩
  obtain_dep ⟨Y₀, hY₀⟩ := jh_value_exists_l (ZF.models_kpi_l (la_model_zf_l S Z tr)) a₀
  have out := hY₀.image_l (N := M) Subtype.val (fun _ _ h => Subtype.ext h) (la_full_l S K₀ tr)
  have eq : Y₀.val = Y := jh_value_unique_l K₀ out hy
  have member : La_d S Y₀.val := Y₀.property
  rw [eq] at member
  balance [la_transitive_l, K₀]

theorem la_predicate_value_l {A a Y : M.Domain} (hA : La_d S A) (ha : La_d S a)
    (hy : InnerModel.Ja_value_d A a Y) : La_d S Y := by
  obtain_dep ⟨Y₀, hY₀⟩ := InnerModel.ja_value_exists_l (ZF.models_kpi_l (la_model_zf_l S Z tr))
    (⟨A, hA⟩ : Nₛ.Domain) ⟨a, ha⟩
  have out := hY₀.image_l Subtype.val (fun _ _ h => Subtype.ext h) (la_full_l S K₀ tr)
  exact InnerModel.ja_value_unique_l K₀ out hy ▸ Y₀.property

theorem la_predicate_order_l {A a C R : M.Domain} (hA : La_d S A) (ha : La_d S a)
    (h : Ra_order_value_d A a C R) : La_d S C ∧ La_d S R := by
  let A₀ : Nₛ.Domain := ⟨A, hA⟩
  let a₀ : Nₛ.Domain := ⟨a, ha⟩
  obtain_dep ⟨C₀, R₀, h₀⟩ := ra_order_value_exists_l (ZF.models_kpi_l (la_model_zf_l S Z tr))
    A₀ a₀
  have out : Ra_order_value_d A₀.val a₀.val C₀.val R₀.val := Ra_order_value_d.image_l
    (M := Nₛ) (N := M) Subtype.val (fun _ _ h => Subtype.ext h) (la_full_l S K₀ tr) h₀
  obtain ⟨hC, hR⟩ := ra_order_value_unique_l K₀ out h
  exact ⟨hC ▸ C₀.property, hR ▸ R₀.property⟩

theorem la_cut_l {A C T : M.Domain} (hA : La_d S A) (hC : La_d S C) (cut : Ra_cut_d A C T) : La_d S T := by
  let ρ : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .mem .newest (.bound 1)
    delta0 := deltaₛ .mem _ _ }
  have sat x : φ.toUnarySchema.denote ρ x ↔ M.mem x A := readₛ Formula.satisfies_mem_iff ..
  obtain_dep ⟨B, hB, hb⟩ := la_separation_l S K₀ tr φ ρ (fun _ => hA) hC
  have eq : B = T := ra_cut_unique_l Z.1
    (ra_cut_iff_l.mpr (fun x => (hb x).trans (and_congr_right fun _ => sat x))) cut
  exact eq ▸ hB

omit tr in
theorem la_insert_l {a b T : M.Domain} (ha : La_d S a) (hb : La_d S b)
    (hT : ∀ x, M.mem x T ↔ M.mem x a ∨ x = b) : La_d S T := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨B, hB⟩ := rd_fun_exists_l k .pair b b b
  obtain_dep ⟨C, hC⟩ := rd_fun_exists_l k .pair a B a
  have hb₀ := la_closed_l S K₀ .pair hb hb hb hB
  have hc₀ := la_closed_l S K₀ .pair ha hb₀ ha hC
  have hu : Rd_fun_d .union C C C T := fun x => (hT x).trans ⟨fun h => h.elim
    (fun xa => ⟨a, (hC a).mpr (.inl rfl), xa⟩) (fun eq => ⟨B, (hC B).mpr (.inr rfl), (hB x).mpr (.inl eq)⟩),
    fun ⟨y, hy, xy⟩ => ((hC y).mp hy).elim (fun eq => .inl (eq ▸ xy))
      (fun eq => .inr (((hB x).mp (eq ▸ xy)).elim id id))⟩
  balance [la_closed_l, K₀]

end Relative
end YesMetaZFC.SetTheory.InnerModel
