import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! # 弱背景中的相对构造类收集与 KP -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 相对构造见证与有界公式值一道进入 Σ₁ 收集，再用同一个原 Jensen 层作结果。 -/
theorem la_collection_l (K : M.Models KPi) {S X : M.Domain} {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x X → ∃ y, La_d S y ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ Y, La_d S Y ∧ ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  let kp := (KPi.models_iff_l.mp K).1
  let e : Fin (n+2) → Fin (n+1+3) := Fin.cases 1 (Fin.cases 2 (fun i => ⟨i.val+4,by omega⟩))
  let ψ : S1_binary (n+1) := { matrix := {
    code := closedₛ .conj (φ.code.erase.rename e) (la0_m (.bound 3) .newest (.bound 1))
    delta0 := deltaₛ .conj (φ.delta0.rename_l e) (la0_delta_l ..) } }
  let η := ρ.push S
  have env x y W : (((η.push x).push y).push W).reindex e = (ρ.push x).push y := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  have mat x y W : ψ.matrix.toUnarySchema.denote ((η.push x).push y) W ↔
      φ.toBinarySchema.denote ρ x y ∧ La0_d S W y := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_rename,env,la0_sat_l kp]
    rfl
  obtain ⟨B,rows⟩ := KP.s1_collection_l kp ψ η X (fun x hx => by
    obtain_dep ⟨y,hy,φy⟩ := total x hx
    obtain_dep ⟨W,hW⟩ := (la_witness_l S kp.1 y).mp hy
    exact ⟨y,(ψ.sat_l ..).mpr ⟨W,(mat x y W).mpr ⟨φy,hW⟩⟩⟩)
  obtain_dep ⟨a,oa,upper⟩ := KPi.ordinal_bound_l K B
  obtain_dep ⟨Y,y⟩ := ja_value_exists_l S K a
  refine ⟨Y,la_layer_l S K ⟨oa,y⟩,fun x hx => ?_⟩
  obtain_dep ⟨v,_,W,wB,cert⟩ := rows x hx
  obtain_dep ⟨test,b,U,bW,_,ob,vU,A,F,rec,ba,bf⟩ := (mat x v W).mp cert
  have j : Ja_value_d S b U := (rc_value_sat_l kp.1 ..).mpr ⟨W,A,F,rec,ba,bf⟩
  exact ⟨v,ja_mono_l S K (oa.transitive b (upper W wB b bW ob)) j y v vU,test⟩

variable (S : M.Domain) (K : M.Models KPi) (tr : M.TransitiveSet S)
local_alias "E" => la_model_l S K
include tr

theorem la_model_collection_l {n} (φ : Delta0BinarySchema n) (ρ : Env E n) (X : (E).Domain)
    (total : ∀ x, (E).mem x X → ∃ y, φ.toBinarySchema.denote ρ x y) :
    ∃ Y : (E).Domain, ∀ x, (E).mem x X → ∃ y, (E).mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  let e : (E).Domain → M.Domain := Subtype.val
  have sat x y : φ.toBinarySchema.denote ρ x y ↔ φ.toBinarySchema.denote (image_env_l e ρ) x.val y.val := by
    have h := la_model_delta_l S K tr φ.delta0 ((ρ.push x).push y)
    rw [image_env_push_l (M := E) (N := M) Subtype.val (ρ.push x) y,
      image_env_push_l (M := E) (N := M) Subtype.val ρ x] at h
    exact (BinarySchema.denote_iff φ.toBinarySchema ρ x y).trans
      (h.trans (BinarySchema.denote_iff φ.toBinarySchema (image_env_l e ρ) x.val y.val).symm)
  obtain_dep ⟨Y,lY,spec⟩ := la_collection_l K φ (image_env_l e ρ) (X := X.val) (fun x hx => by
    let x₀ : (E).Domain := ⟨x,la_transitive_l S K tr X.property hx⟩
    obtain_dep ⟨y,hy⟩ := total x₀ hx
    exact ⟨y.val,y.property,(sat x₀ y).mp hy⟩)
  refine ⟨⟨Y,lY⟩,fun x hx => ?_⟩
  obtain_dep ⟨y,yY,hy⟩ := spec x.val hx
  let y₀ : (E).Domain := ⟨y,la_transitive_l S K tr lY yY⟩
  exact ⟨y₀,yY,(sat x y₀).mpr hy⟩

/-- 有界分离、收集和有限集合运算保持在原相对层内。 -/
theorem la_model_kp_l : (E).Models KP := by
  let kp := (KPi.models_iff_l.mp K).1
  have ext := la_model_ext_l S K tr
  have same (x y : (E).Domain) : (∀ z, (E).mem z x ↔ (E).mem z y) ↔ x.val = y.val := by
    change (∀ z : (E).Domain, M.mem z.val x.val ↔ M.mem z.val y.val) ↔ x.val = y.val
    exact ⟨fun h => congrArg Subtype.val (ext.eq_of_same_members x y h),fun h => h ▸ (fun _ => Iff.rfl)⟩
  refine ⟨ext,fun p hp => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hp with
  | extensionality =>
    simp only [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kp
    exact (Axioms.satisfies_emptySet_iff f).mpr
      ⟨⟨z,la_ordinal_l S K tr (Structure.IsOrdinal.of_no_members hz)⟩,fun x => hz x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain_dep ⟨p,hp⟩ := KP.exists_pair kp x.val y.val
    exact ⟨⟨p,la_closed_l S K .pair x.property y.property y.property hp⟩,
      fun z => (hp z.val).trans (or_congr (same z x).symm (same z y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtain_dep ⟨p,hp⟩ := KP.exists_union kp x.val
    refine ⟨⟨p,la_closed_l S K .union x.property x.property x.property hp⟩,fun z => (hp z.val).trans ?_⟩
    exact ⟨fun ⟨a,ha,hz⟩ => ⟨⟨a,la_transitive_l S K tr x.property ha⟩,ha,hz⟩,
      fun ⟨a,ha,hz⟩ => ⟨a.val,ha,hz⟩⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    intro x hx
    obtain_dep ⟨z,hz⟩ := hx
    obtain_dep ⟨y,hy,min⟩ := KP.mem_minimal_exists_d kp ⟨z.val,hz⟩
    exact ⟨⟨y,la_transitive_l S K tr x.property hy⟩,hy,fun q hq => min q.val hq⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    obtain_dep ⟨ω,hw,_⟩ := KPi.exists_omega_l K
    have hω := la_ordinal_l S K tr (hw.isOrdinal kp)
    refine ⟨⟨ω,hω⟩,?_,fun x hx => ?_⟩
    · obtain_dep ⟨z,hz,zω⟩ := hw.1.1
      exact ⟨⟨z,la_transitive_l S K tr hω zω⟩,fun x => hz x.val,zω⟩
    · obtain_dep ⟨y,succ,yω⟩ := hw.1.2 x.val hx
      refine ⟨⟨y,la_transitive_l S K tr hω yω⟩,fun z => (succ z.val).trans (or_congr_right ?_),yω⟩
      exact ⟨fun h a => h a.val,fun h => (same z x).mp h ▸ (fun _ => Iff.rfl)⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro p
    exact (Axioms.Schema.separation_sat_iff_d ⟨p,f⟩ φ.toUnarySchema).mpr (la_model_separation_l S K tr φ ⟨p,f⟩)
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro p
    exact (Axioms.Schema.collection_sat_iff_d ⟨p,f⟩ φ.toBinarySchema).mpr (la_model_collection_l S K tr φ ⟨p,f⟩)

theorem la_model_kpi_wf_l (wf : WellFounded M.mem) : (E).Models KPi := by
  have wf' : WellFounded (E).mem := InvImage.wf Subtype.val wf
  exact KPi.models_iff_l.mpr ⟨la_model_kp_l S K tr,fun _ _ step x => wf'.induction x step⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
