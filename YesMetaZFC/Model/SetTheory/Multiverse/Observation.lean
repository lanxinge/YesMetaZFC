import YesMetaZFC.Model.SetTheory.Multiverse.Code

/-! # 观察者、可定义世界与观察者内部的模型性 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal
universe u

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 观察者携带解释集合结构码和公式所需的背景及其自然数对象。 -/
structure Mv_bg_m where
  model : Structure.{u}
  zf : model.Models ZF
  omega : model.Domain
  natural : model.IsOmega omega

namespace Mv_bg_m
variable (B : Mv_bg_m.{u})

noncomputable abbrev pair_l := kp_pair_l (ZF.modelsKP B.zf)
noncomputable abbrev world_m := Mv_code_m B.pair_l

/-- 由背景的完整内部 ZFC 证书取得被观察世界的 ZFC 模型性。 -/
theorem models_l {M : B.world_m} (z : M.zfc_d B.omega) : M.native_l.Models ZFC :=
  z.native_l B.pair_l B.zf B.natural

noncomputable def inside_l (M : B.world_m) (z : M.zfc_d B.omega) (w : M.native_l.Domain)
    (hw : M.native_l.IsOmega w) : Mv_bg_m.{u} :=
  ⟨M.native_l, ZFC.models_zf_l (B.models_l z), w, hw⟩

/-- 被观察结构的载体及隶属图都通过原世界中的公式和参数定义。若它们在该世界中
    已有集合码，模型性须经其自己的全部内部公理检验。真类按相对化公理模式解释。 -/
noncomputable def realizes_d (M N : B.world_m) (z : M.zfc_d B.omega) : Prop :=
  let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (B.models_l z)))
  M.defines_d B.omega N.carrier ∧ M.defines_rel_d B.omega N.rel ∧ N.zfc_d B.omega ∧
    ∀ K : Mv_code_m J,
      (∀ a : M.native_l.Domain, M.native_l.mem a K.carrier ↔ B.model.mem a.val N.carrier) →
      (∀ a b : M.native_l.Domain, M.native_l.PairMember J a b K.rel ↔
        B.model.PairMember B.pair_l a.val b.val N.rel) →
      ∀ w, M.native_l.IsOmega w → K.zfc_d w

/-- 家族成员按隶属同构识别，见证图在当前观察者内。 -/
noncomputable def member_d (C : B.model.Domain → Prop) (M : B.world_m) : Prop :=
  ∃ N : B.world_m, C N.code ∧ M.iso_d N

theorem iso_refl_l (M : B.world_m) : M.iso_d M := by
  obtain ⟨a⟩ := B.model.nonempty
  let ρ : Env B.model 0 := ⟨Fin.elim0,fun _ => a⟩
  let φ := BinarySchema.identityValue
  have read x y := Formula.denote_identityValue_iff B.zf.1 ρ x y
  obtain_dep ⟨f,hf,r⟩ := ZF.exists_setFunctionFromTo_of_denote B.zf B.pair_l φ ρ
    (source := M.carrier) (target := M.carrier)
    (fun x _ => ⟨x,(read x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((read x y).mp hy).symm.trans ((read x z).mp hz))
    (fun x y hx h => ((read x y).mp h) ▸ hx)
  have eq x y (p : B.model.PairMember B.pair_l x y f) := (read x y).mp ((r x y).mp p).2
  exact ⟨f,⟨⟨hf,fun x y z p q => (eq x z p).trans (eq y z q).symm⟩,
    fun x hx => ⟨x,hx,(r x x).mpr ⟨hx,(read x x).mpr rfl⟩⟩⟩,
    fun x y a b hx hy => by rw [← eq x a hx,← eq y b hy]⟩

/-- N 以自己的 ω 和世界码看 M。可数化与良基幻觉只索取结构码及相应的观察。 -/
noncomputable def observes_d (N M : B.world_m) (z : N.zfc_d B.omega)
    (test : (V : Mv_bg_m.{u}) → V.world_m → Prop) : Prop :=
  ∃ (w : N.native_l.Domain) (hw : N.native_l.IsOmega w),
    let V := B.inside_l N z w hw
    ∃ K : V.world_m, N.reads_d V.pair_l K M ∧ test V K

/-- 将观察者的可数性见证读到外部，所得上界是观察者的 ω 的载体。 -/
theorem countability_bound_l {N M : B.world_m} {z : N.zfc_d B.omega}
    (h : B.observes_d N M z (fun V K => K.countable_d V.omega)) :
    ∃ w : N.native_l.Domain, N.native_l.IsOmega w ∧
      ∃ e : M.native_l.Domain → {k // N.native_l.mem k w}, Function.Injective e := by
  obtain_dep ⟨w, hw, K, ⟨X, f, carrier, bij, _⟩, g, inj⟩ := h
  have pre (a : M.native_l.Domain) : ∃ x : K.native_l.Domain, B.model.PairMember B.pair_l x.val.val a.val f := by
    obtain_dep ⟨x, hx, xa⟩ := bij.2 a.val a.property
    obtain ⟨p, rfl, hp⟩ := (carrier x).mp hx
    exact ⟨⟨p, hp⟩, xa⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice pre
  have num (a : M.native_l.Domain) : ∃ k : {k // N.native_l.mem k w},
      N.native_l.PairMember (B.inside_l N z w hw).pair_l (p a).val k.val g := by
    obtain_dep ⟨k, hk, h⟩ := inj.1.2.2 (p a).val (p a).property
    exact ⟨⟨k, hk⟩, h⟩
  obtain ⟨e, he⟩ := Classical.axiomOfChoice num
  refine ⟨w, hw, e, fun {a b} eq => ?_⟩
  have same : (p a).val = (p b).val := inj.2 _ _ _ ((congrArg Subtype.val eq) ▸ he a) (he b)
  exact Subtype.ext (bij.1.1.1.2 _ _ _ ((congrArg Subtype.val same) ▸ hp a) (hp b))

end Mv_bg_m
end YesMetaZFC.SetTheory.Multiverse
