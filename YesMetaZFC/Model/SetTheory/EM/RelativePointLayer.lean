import YesMetaZFC.Model.SetTheory.EM.CollapseRelativeLayer
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax

/-! # 沿同一坍塌图反映不可分辨点上的实际相对层 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

/-- 在传递载体内部相对化一个封闭句子，恰好读取外部实际成员层的同一句子。 -/
private theorem er_layer_sentence_l {C W : M.Domain} (tr : M.TransitiveSet C) (tw : M.TransitiveSet W)
    {nc : Nonempty {x // M.mem x C}} (nw : Nonempty {x // M.mem x W}) (wc : M.mem W C)
    (φ : Sentence) (f : FreeVarId → (rt_model_l C nc).Domain) :
    Formula.satisfies (⟨fun _ => ⟨W,wc⟩,f⟩ : Env (rt_model_l C nc) 1)
      (lr_rel_m φ.formula .newest Fin.elim0) ↔ (rt_model_l W nw).SatisfiesSentence φ := by
  let N := rt_model_l C nc
  let w : N.Domain := ⟨W,wc⟩
  have ht : N.TransitiveSet w := fun a ha b hb => tw a.val ha b.val hb
  have ns : Nonempty {a : N.Domain // N.mem a w} := nw.elim fun a => ⟨⟨⟨a.val,tr W wc a.val a.property⟩,a.property⟩⟩
  let A := rt_model_l w ns
  let E := rt_model_l W nw
  let H (a : A.Domain) (b : E.Domain) := a.val.val = b.val
  have left (a : A.Domain) : ∃ b, H a b := ⟨⟨a.val.val,a.property⟩,rfl⟩
  have right (b : E.Domain) : ∃ a, H a b := ⟨⟨⟨b.val,tr W wc b.val b.property⟩,b.property⟩,rfl⟩
  have mem {a b : A.Domain} {c d : E.Domain} (ac : H a c) (bd : H b d) : A.mem a b ↔ E.mem c d :=
    show M.mem a.val.val b.val.val ↔ M.mem c.val d.val from ac ▸ bd ▸ Iff.rfl
  obtain ⟨a⟩ := A.nonempty
  let ρ : Env A 0 := ⟨Fin.elim0,fun _ => a⟩
  have sat : Formula.satisfies ρ φ.formula ↔ A.SatisfiesSentence φ := by
    rw [Structure.satisfiesSentence_iff]
    exact ⟨fun h g => (Formula.closed_env_l φ.formula φ.freeClosed (ρ := ρ) (η := ⟨Fin.elim0,g⟩) rfl).mp h,
      fun h => h ρ.free⟩
  exact (sc_relative_sat_l ht ns φ.formula φ.freeClosed ρ (⟨fun _ => w,f⟩ : Env N 1)
    .newest Fin.elim0 rfl (fun i => Fin.elim0 i)).trans
    (sat.trans (pc_sentence_l H left right (fun {_ _ _ _} => mem) φ))

/-- 源点相对层的整套 ZFC 与精确序数截口，沿固定实数种子的实际初等图一起反映。 -/
theorem er_point_layer_l (z : M.Models ZF) {S C X k a b Y : M.Domain}
    (ts : M.TransitiveSet S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (fix : Rd_entry_d S S k) (ab : Rd_entry_d a b k)
    (lev : Ja_value_d S b Y) (cut : ∀ y, M.mem y b ↔ M.mem y Y ∧ M.IsOrdinal y)
    {ny : Nonempty {x // M.mem x Y}} (zY : (rt_model_l Y ny).Models ZFC) :
    ∃ W, Ja_value_d S a W ∧ (∀ y, M.mem y a ↔ M.mem y W ∧ M.IsOrdinal y) ∧
      ∃ nw : Nonempty {x // M.mem x W}, (rt_model_l W nw).Models ZFC := by
  let U := rt_model_l C nc
  let N := rt_model_l X nx
  let s : U.Domain := ⟨S,kf.input_mem_of_pairMember fix⟩
  let t : N.Domain := ⟨S,kf.output_mem_of_pairMember fix⟩
  let α : U.Domain := ⟨a,kf.input_mem_of_pairMember ab⟩
  let β : N.Domain := ⟨b,kf.output_mem_of_pairMember ab⟩
  let K := ZF.models_kpi_l z
  obtain ⟨w,hw⟩ := ja_value_exists_l s (ZF.models_kpi_l zC) α
  obtain_dep ⟨v,hv,wv⟩ := kf.2.2 w.val w.property
  let y : N.Domain := ⟨v,hv⟩
  let ρ : Env U 3 := ⟨Fin.cases s (Fin.cases α fun _ => w),fun _ => s⟩
  let τ : Env N 3 := ⟨Fin.cases t (Fin.cases β fun _ => y),fun _ => t⟩
  let φ := ja_value_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have vy : Ja_value_d t β y := (ja_value_sat_l τ (.bound 0) (.bound 1) (.bound 2)).mp
    ((elem φ (ja_value_m_freeClosed _ _ _ rfl rfl rfl) ρ τ (Fin.cases fix (Fin.cases ab fun _ => wv))).mp
      ((ja_value_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr hw))
  have up {D : M.Domain} (tr : M.TransitiveSet D) (nd : Nonempty {x // M.mem x D})
      {s a p : (rt_model_l D nd).Domain} (cert : Ja_value_d s a p) : Ja_value_d s.val a.val p.val := by
    let e : (rt_model_l D nd).Domain → M.Domain := Subtype.val
    have ei : Function.Injective e := fun _ _ h => Subtype.ext h
    have full (q : (rt_model_l D nd).Domain) x : M.mem x (e q) ↔
        ∃ b : (rt_model_l D nd).Domain, (rt_model_l D nd).mem b q ∧ e b = x :=
      ⟨fun hx => ⟨⟨x,tr q.val q.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,h⟩ => h ▸ hb⟩
    exact ja_value_image_l (M := rt_model_l D nd) (N := M) e ei full (S := s) (α := a) (Y := p) cert
  have wlev : Ja_value_d (M := M) S a w.val := up trC nc (s := s) (a := α) (p := w) hw
  have vlev : Ja_value_d (M := M) S b v := up trX nx (s := t) (a := β) (p := y) vy
  have eY : v = Y := ja_value_unique_l S K vlev lev
  have YX : M.mem Y X := eY ▸ hv
  have WY : Rd_entry_d w.val Y k := eY ▸ wv
  have tw := ja_transitive_l S K ts wlev
  have ty := ja_transitive_l S K ts lev
  let σ : Env U 2 := ⟨Fin.cases α (fun _ => w),fun _ => α⟩
  let η : Env N 2 := ⟨Fin.cases β (fun _ => ⟨Y,YX⟩),fun _ => β⟩
  let ψ : Formula 1 2 := .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 2)) (KP.ord0_m .newest)))
  have sat (T : Structure.{u}) (kT : T.Models KP) (ζ : Env T 2) : Formula.satisfies ζ ψ ↔
      ∀ y : T.Domain, T.mem y (ζ.bound 0) ↔ T.mem y (ζ.bound 1) ∧ T.IsOrdinal y := by
    simp only [ψ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_conj_iff,KP.ord0_sat_l kT]
    rfl
  have cutU (p : U.Domain) : U.mem p α ↔ U.mem p w ∧ U.IsOrdinal p := ((sat U (ZF.modelsKP zC) σ).mp
    ((elem ψ (by decide) σ η (Fin.cases ab (fun _ => WY))).mpr
      ((sat N (ZF.modelsKP zX) η).mpr fun b => (cut b.val).trans
        (and_congr_right fun _ => (rt_ordinal_iff_l trX nx (ZF.modelsKP z) b).symm)))) p
  have height q : M.mem q a ↔ M.mem q w.val ∧ M.IsOrdinal q := by
    constructor
    · intro h
      let p : U.Domain := ⟨q,trC a α.property q h⟩
      obtain ⟨hw,oq⟩ := (cutU p).mp h
      exact ⟨hw,(rt_ordinal_iff_l trC nc (ZF.modelsKP z) p).mp oq⟩
    · rintro ⟨h,ho⟩
      let p : U.Domain := ⟨q,trC w.val w.property q h⟩
      exact (cutU p).mpr ⟨h,(rt_ordinal_iff_l trC nc (ZF.modelsKP z) p).mpr ho⟩
  let ρ₁ : Env U 1 := ⟨fun _ => w,fun _ => w⟩
  let τ₁ : Env N 1 := ⟨fun _ => ⟨Y,YX⟩,fun _ => ⟨Y,YX⟩⟩
  have nw : Nonempty {x // M.mem x w.val} := by
    obtain ⟨q⟩ := ny
    obtain_dep ⟨p,hp,_⟩ := (Formula.satisfies_existsMem_iff ρ₁ .newest .truth).mp
      ((elem (Formula.existsMem .newest .truth) (by decide) ρ₁ τ₁ (fun _ => WY)).mpr
        ((Formula.satisfies_existsMem_iff τ₁ .newest .truth).mpr ⟨⟨q.val,trX Y YX q.val q.property⟩,q.property,True.intro⟩))
    exact ⟨⟨p.val,hp⟩⟩
  refine ⟨w.val,wlev,height,nw,⟨rt_model_ext_l z.1 tw nw,fun θ hθ => ?_⟩⟩
  let θ₁ := lr_rel_m θ.formula (.newest : Term 1) Fin.elim0
  have hc : θ₁.FreeClosed := lr_rel_closed_l θ.formula θ.freeClosed _ _ rfl (fun i => Fin.elim0 i)
  exact (er_layer_sentence_l trC tw nw w.property θ ρ₁.free).mp
    ((elem θ₁ hc ρ₁ τ₁ (fun _ => WY)).mpr ((er_layer_sentence_l trX ty ny YX θ τ₁.free).mpr (zY.2 θ hθ)))

end YesMetaZFC.SetTheory.Internal
