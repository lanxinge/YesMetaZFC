import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence

/-! # 传递模型的相对 Jensen 方程与识别 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u

private theorem ja_s1_up_l {M : Structure.{u}} {C : M.Domain} (tr : M.TransitiveSet C)
    (nc : Nonempty {x // M.mem x C}) {n} (s : S1_binary n)
    (ρ : Env (rt_model_l C nc) n) (a b : (rt_model_l C nc).Domain) :
    s.schema.denote ρ a b → s.schema.denote (image_env_l Subtype.val ρ) a.val b.val := by
  rw [S1_binary.sat_l,S1_binary.sat_l]
  rintro ⟨w,hw⟩
  refine ⟨w.val,(UnarySchema.denote_iff s.matrix.toUnarySchema _ _).mpr ?_⟩
  have hw' := (UnarySchema.denote_iff s.matrix.toUnarySchema _ w).mp hw
  simpa only [@image_env_push_l (rt_model_l C nc) M Subtype.val] using
    (rt_model_delta_l tr nc s.matrix.delta0 _).mp hw'

private theorem ja_jh_up_l {M : Structure.{u}} {C : M.Domain} (tr : M.TransitiveSet C)
    (nc : Nonempty {x // M.mem x C}) (hm : M.Models KP) (hc : (rt_model_l C nc).Models KP)
    (Y T : (rt_model_l C nc).Domain) (h : Jh_step_d Y T) : Jh_step_d (M := M) Y.val T.val := by
  let ρ : Env (rt_model_l C nc) 0 := ⟨Fin.elim0,fun _ => Y⟩
  let τ : Env M 0 := image_env_l Subtype.val ρ
  have hs : jh_step_s.schema.denote ρ Y T := (jh_step_sat_l hc ρ Y T).mpr h
  have up : jh_step_s.schema.denote τ Y.val T.val := @ja_s1_up_l M C tr nc 0 jh_step_s ρ Y T hs
  exact (jh_step_sat_l (M := M) hm τ Y.val T.val).mp up

theorem ja_local_equation_l {M : Structure.{u}} (hZF : M.Models ZF) {C α : M.Domain}
    (tr : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (z : (rt_model_l C nc).Models ZF) (S : (rt_model_l C nc).Domain)
    (sub : M.MemberSubset α C) {X : M.Domain} (lev : Relative.Ja_value_d S.val α X) :
    ∀ x, M.mem x X ↔ M.mem x S.val ∨ ∃ a : (rt_model_l C nc).Domain, M.mem a.val α ∧
      ∃ Y T : (rt_model_l C nc).Domain, Relative.Ja_value_d S a Y ∧ Jh_step_d Y T ∧ M.mem x T.val := by
  let kp := ZF.models_kpi_l hZF
  let kq := ZF.models_kpi_l z
  have ja {a Y : (rt_model_l C nc).Domain} (h : Relative.Ja_value_d S a Y) :
      Relative.Ja_value_d S.val a.val Y.val := ja_s1_up_l tr nc (rc_value_s Relative.ja_op_s) (Relative.ja_env_l S) a Y h
  have jh {Y T : (rt_model_l C nc).Domain} (h : Jh_step_d Y T) : Jh_step_d (M := M) Y.val T.val :=
    ja_jh_up_l tr nc (ZF.modelsKP hZF) (ZF.modelsKP z) Y T h
  intro x
  apply (Relative.ja_equation_l S.val kp lev x).trans
  apply or_congr_right
  constructor
  · rintro ⟨a,ha,Y,y,T,t,hx⟩
    let a₀ : (rt_model_l C nc).Domain := ⟨a,sub a ha⟩
    obtain ⟨Y₀,y₀⟩ := Relative.ja_value_exists_l S kq a₀
    obtain ⟨T₀,t₀⟩ := jh_step_exists_l kq Y₀
    have y₁ : Relative.Ja_value_d (M := M) S.val a Y₀.val := @ja a₀ Y₀ y₀
    have eY : Y₀.val = Y := Relative.ja_value_unique_l S.val kp y₁ y
    have t₁ : Jh_step_d (M := M) Y₀.val T₀.val := @jh Y₀ T₀ t₀
    rw [eY] at t₁
    have eT : T₀.val = T := jh_step_unique_l kp t₁ t
    exact_pack ⟨a₀,ha,Y₀,T₀,y₀,t₀,eT.symm ▸ hx⟩
  · rintro ⟨a,ha,Y,T,y,t,hx⟩
    exact_pack ⟨a.val,ha,Y.val,@ja a Y y,T.val,@jh Y T t,hx⟩

/-- 在序数高度处截取的外部相对构造层恰是传递模型内部的整个相对构造类。 -/
theorem ja_level_class_l {M : Structure.{u}} (hZF : M.Models ZF) {C α Y : M.Domain}
    (tr : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (z : (rt_model_l C nc).Models ZF) (S : (rt_model_l C nc).Domain)
    (ord : M.IsOrdinal α) (read : ∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x)
    (hy : Ja_value_d S.val α Y) :
    M.MemberSubset Y C ∧ ∀ x : (rt_model_l C nc).Domain, M.mem x.val Y ↔ La_d S x := by
  let kp := ZF.modelsKP hZF
  let kq := ZF.modelsKP z
  let hM := ZF.models_kpi_l hZF
  let hC := ZF.models_kpi_l z
  have eqn := ja_local_equation_l hZF tr nc z S (fun x hx => ((read x).mp hx).1) hy
  refine ⟨?_,fun x => ⟨?_,?_⟩⟩
  · intro x hx
    rcases (eqn x).mp hx with hs | ⟨_,_,_,V,_,_,hv⟩
    · exact tr S.val S.property x hs
    · exact tr V.val V.property x hv
  · intro hx
    rcases (eqn x.val).mp hx with hs | ⟨a,ha,U,V,u,v,hv⟩
    · obtain ⟨o,ho⟩ := KP.exists_empty kq
      obtain ⟨B,hB⟩ := ja_value_exists_l S hC o
      exact ⟨o,B,⟨Structure.IsOrdinal.of_no_members ho,hB⟩,
        (ja_zero_l S hC ho hB).symm ▸ hs⟩
    · have oa := rt_ordinal_l tr nc a (ord.mem ha)
      obtain_dep ⟨b,ob,sb⟩ := KP.ordinal_successor_l kq oa
      obtain ⟨B,hB⟩ := ja_value_exists_l S hC b
      exact ⟨b,B,⟨ob,hB⟩,(ja_equation_l S hC hB x).mpr
        (Or.inr ⟨a,sb.predecessor_mem,U,u,V,v,hv⟩)⟩
  · rintro ⟨a,V,⟨oa,hV⟩,xV⟩
    have ha := (read a.val).mpr ⟨a.property,(rt_ordinal_iff_l tr nc kp a).mp oa⟩
    have hV' : Ja_value_d (M := M) S.val a.val V.val :=
      ja_s1_up_l tr nc (rc_value_s ja_op_s) (ja_env_l S) a V hV
    obtain ⟨W,hW⟩ := jh_step_exists_l hM V.val
    exact (ja_equation_l S.val hM hy x.val).mpr
      (Or.inr ⟨a.val,ha,V.val,hV',W,hW,(jh_step_spec_l hM hW).2.1 x.val xV⟩)

/-- 相对构造类在自己的语义里也逐层构造全部元素。 -/
theorem la_model_all_l {M : Structure.{u}} (hZF : M.Models ZF) {S : M.Domain} (ts : M.TransitiveSet S) :
    let hM := ZF.models_kpi_l hZF
    let N := la_model_l S hM
    ∀ x : N.Domain, La_d (⟨S,la_seed_l S hM⟩ : N.Domain) x := by
  dsimp only
  let hM := ZF.models_kpi_l hZF
  let N := la_model_l S hM
  let S₀ : N.Domain := ⟨S,la_seed_l S hM⟩
  have native := la_model_zf_l S hZF ts
  let e : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (x : N.Domain) y : M.mem y (e x) ↔ ∃ z : N.Domain, N.mem z x ∧ e z = y :=
    ⟨fun hy => ⟨⟨y,la_transitive_l S hM ts x.property hy⟩,hy,rfl⟩,
      fun ⟨z,hz,eq⟩ => eq ▸ hz⟩
  intro x
  obtain_dep ⟨a,V,⟨oa,hV⟩,xV⟩ := x.property
  let a₀ : N.Domain := ⟨a,la_ordinal_l S hM ts oa⟩
  let σ : Env N 1 := ⟨fun _ => a₀,fun _ => a₀⟩
  let τ : Env M 1 := image_env_l e σ
  have oa₀ : M.IsOrdinal (Definitional.Term.eval τ (.newest : Term 1)) := oa
  have ord : N.IsOrdinal a₀ := (KP.ord0_sat_l (ZF.modelsKP native) σ .newest).mp
    ((delta0_image_l e inj full (KP.ord0_delta_l .newest) σ).mpr
      ((KP.ord0_sat_l (ZF.modelsKP hZF) τ .newest).mpr oa₀))
  obtain ⟨U,hU⟩ := ja_value_exists_l S₀ (ZF.models_kpi_l native) a₀
  have up : Ja_value_d (M := M) S a U.val :=
    ja_value_image_l (M := N) (N := M) e inj full (S := S₀) (α := a₀) (Y := U) hU
  have eq := ja_value_unique_l S hM hV up
  exact ⟨a₀,U,⟨ord,hU⟩,show M.mem x.val U.val from eq ▸ xV⟩

/-- 顶层的 ZF 模型性及自身相对构造性直接来自同一个传递模型内的相对构造类。 -/
theorem ja_level_zf_l {M : Structure.{u}} (hZF : M.Models ZF) {C α Y : M.Domain}
    (tr : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (z : (rt_model_l C nc).Models ZF) (S : (rt_model_l C nc).Domain)
    (ts : M.TransitiveSet S.val) (ord : M.IsOrdinal α) (read : ∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x)
    (hy : Ja_value_d S.val α Y) :
    ∃ ny : Nonempty {x // M.mem x Y}, (rt_model_l Y ny).Models ZF ∧
      ∃ s : (rt_model_l Y ny).Domain, s.val = S.val ∧ ∀ x : (rt_model_l Y ny).Domain, La_d s x := by
  let hC := ZF.models_kpi_l z
  let N := la_model_l S hC
  have ⟨sub,level⟩ := ja_level_class_l hZF tr nc z S ord read hy
  have ny : Nonempty {x // M.mem x Y} := ⟨⟨S.val,(level S).mpr (la_seed_l S hC)⟩⟩
  let M₀ := rt_model_l Y ny
  let H : N.Domain → M₀.Domain → Prop := fun x y => x.val.val = y.val
  have ts' : (rt_model_l C nc).TransitiveSet S := fun x hx y hy => ts x.val hx y.val hy
  have left (x : N.Domain) : ∃ y, H x y := ⟨⟨x.val.val,(level x.val).mpr x.property⟩,rfl⟩
  have right (x : M₀.Domain) : ∃ y, H y x := by
    let y : (rt_model_l C nc).Domain := ⟨x.val,sub x.val x.property⟩
    exact ⟨⟨y,(level y).mp x.property⟩,rfl⟩
  have mem {x y : N.Domain} {a b : M₀.Domain} (hx : H x a) (hy : H y b) : N.mem x y ↔ M₀.mem a b := by
    exact show M.mem x.val.val y.val.val ↔ M.mem a.val b.val from hx ▸ hy ▸ Iff.rfl
  have zn := la_model_zf_l S z ts'
  have zM := pc_models_l H left right (fun {_ _ _ _} => mem)
    (fun {_ _ _} xy xw => Subtype.ext (xy.symm.trans xw)) zn
  let s : M₀.Domain := ⟨S.val,(level S).mpr (la_seed_l S hC)⟩
  let o : N.Domain := ⟨S,la_seed_l S hC⟩
  refine ⟨ny,zM,s,rfl,fun x => ?_⟩
  obtain ⟨p,px⟩ := right x
  let σ : Env N 2 := ⟨Fin.cases o (fun _ => p),fun _ => o⟩
  let τ : Env M₀ 2 := ⟨Fin.cases s (fun _ => x),fun _ => s⟩
  exact (la_sat_l (ZF.modelsKP zM) τ (.bound 0) (.bound 1)).mp
    ((pc_formula_l H left right (fun {_ _ _ _} => mem) (la_m (.bound 0) (.bound 1))
      (la_m_freeClosed _ _ rfl rfl) σ τ (Fin.cases rfl (fun _ => px))).mp
      ((la_sat_l (ZF.modelsKP zn) σ (.bound 0) (.bound 1)).mpr (la_model_all_l z ts' p)))

/-- 给定实际传递模型，从自身的序数截口构造相对顶层，并精确刻画何时等于该模型。 -/
theorem ja_transitive_recognition_l {M : Structure.{u}} (hZF : M.Models ZF) {C : M.Domain}
    (tr : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (z : (rt_model_l C nc).Models ZF) (S : (rt_model_l C nc).Domain) :
    ∃ α Y, M.IsOrdinal α ∧ (∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧
      Ja_value_d S.val α Y ∧ (Y = C ↔ ∀ x : (rt_model_l C nc).Domain, La_d S x) := by
  let kp := ZF.modelsKP hZF
  obtain ⟨α,sep⟩ := ZF.separation_exists_d hZF ({ code := closedₛ KP.ord0_m .newest } : UnarySchema 0)
    ⟨Fin.elim0, fun _ => C⟩ C
  have read x : M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x :=
    (sep x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l kp ..)
  have ord : M.IsOrdinal α := KP.ordinal_of_transitive_l kp
    (fun x hx y hy => (read y).mpr ⟨tr x ((read x).mp hx).1 y hy,((read x).mp hx).2.mem hy⟩)
    fun x hx => ((read x).mp hx).2
  obtain ⟨Y,hy⟩ := ja_value_exists_l S.val (ZF.models_kpi_l hZF) α
  have ⟨sub,level⟩ := ja_level_class_l hZF tr nc z S ord read hy
  exact_pack ⟨α,Y,ord,read,hy,⟨fun eq x => (level x).mp (eq.symm ▸ x.property),
    fun con => hZF.1.eq_of_same_members _ _ fun x => ⟨sub x,fun hx => (level ⟨x,hx⟩).mpr (con ⟨x,hx⟩)⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
