import YesMetaZFC.SetTheory.Stationary.CountableLimitBlueprint
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport
import YesMetaZFC.Model.SetTheory.EM.BlueprintQuotient
import YesMetaZFC.Model.SetTheory.EM.BlueprintTailSupport
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalHeight
import YesMetaZFC.Model.SetTheory.EM.CollapseRelativeLayer
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 实际 B_N 的外部 EM 商在相对构造层中取值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive Ideal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

theorem Cr_task_domain_d.unique_l {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    (hE : Extensional M) {ω B J J' : M.Domain}
    (h : Cr_task_domain_d I ω B J) (h' : Cr_task_domain_d I ω B J') : J = J' := by
  obtain_dep ⟨C,Q,T,c,q,l,j⟩ := h
  obtain_dep ⟨C',Q',T',c',q',l',j'⟩ := h'
  have eqC := scode_unique_l I hE c c'
  have eqQ := hE.eq_of_same_members Q Q' fun x => (q x).trans (q' x).symm
  subst C' Q'
  have eqT := hE.eq_of_same_members T T' fun x => (l x).trans (l' x).symm
  subst T'
  exact hE.eq_of_same_members J J' fun x => (j x).trans (j' x).symm

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cr_models_zfc_l hZFC h)))

/-- 用秩段的满成员对应拉回 ω 副本的可达性，再读取标准初段。 -/
theorem Cr_rank_iso_d.omega_standard_l {e : M.Domain → E.Domain} {q j f D v : E.Domain}
    {b w : (N).Domain} (rel : Cr_rank_iso_d hZFC h e q j f D b) (tb : (N).TransitiveSet b)
    (hw : (N).IsOmega w) (wv : Cr_rank_copy_d hZFC h e q j f w v) (acc : Acc E.mem v) :
    Omega_std_d (M := N) w := by
  have wb := (rel.left w).mpr ⟨v,wv⟩
  have K := ZF.modelsKP NZ
  have step x (a : Acc E.mem x) : ∀ p, Cr_rank_copy_d hZFC h e q j f p x → (N).mem p w → Acc (N).mem p := by
    induction a with
    | intro x _ ih =>
      intro p px pw
      refine .intro p (fun r rp => ?_)
      have rw := hw.transitive K p pw r rp
      obtain_dep ⟨y,ry⟩ := (rel.left r).mp (tb w wb r rw)
      exact ih y ((rel.compare r p y x ry px).2.mp rp) r ry rw
  apply (std_omega_acc_iff_l K hw).mp
  refine .intro w (fun p pw => ?_)
  obtain_dep ⟨x,px⟩ := (rel.left p).mp (tb w wb p pw)
  exact step x (acc.inv ((rel.compare p w x v px wv).2.mp pw)) p px pw

/-- 用同一 B_N 的字面蓝图等号和成员构造外部项商；取值在实际相对层中保持全部原公式。 -/
theorem cr_limit_em_image_l {e : M.Domain → E.Domain} {q j f D Y BN : E.Domain}
    {b w r t S X c H J d R' : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (level : Relative.Ja_value_d S t X) (tc : Tc_d (M := N) r S) (ot : (N).IsOrdinal t)
    (source : Smem_d I c X R') (space : Baire_d I w r)
    (rtSource : ∃ hwX : (N).mem w X, ∃ hrX : (N).mem r X, ∃ nx : Nonempty {p // (N).mem p X},
        ∃ zX : (rt_model_l X nx).Models ZF,
          Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,hwX⟩ : (rt_model_l X nx).Domain) ⟨r,hrX⟩ ∧
          (∀ x : (rt_model_l X nx).Domain, Op_d (⟨r,hrX⟩ : (rt_model_l X nx).Domain) x) ∧
          ∃ s : (rt_model_l X nx).Domain, s.val = S ∧ ∀ x, Relative.La_d s x)
    (tasks : Cr_task_domain_d I w r J) (ind : Mc_indiscernible_d I w c X r r H)
    (hHκ : (N).MemberSubset H t)
    (bp : Bp_set_d I w c X r r H J d) (copy : Cr_rank_copy_d hZFC h e q j f d BN)
    (tb : (N).TransitiveSet b) (rank : V_d I t b) (within : (N).MemberSubset X b)
    (layer : ∀ x, E.mem x Y ↔ ∃ p, (N).mem p X ∧ Cr_rank_copy_d hZFC h e q j f p x) :
    let kp := ZF.models_kpi_l NZ
    let ext := smem_ext_l I source.1 source.2 (Relative.ja_transitive_l S kp tc.1 level) NZ.1
    let ord := Relative.ja_ordinal_subset_l kp tc.1 ot level
    let reals : (N).MemberSubset r X := fun z hz => Relative.ja_seed_l S kp level z (tc.1 r tc.2.1 z hz)
    ∃ Cw Sw T Dw K Cf Q S₁ P T₁ A F,
    ∃ weak : Wsk_d I w c X r Cw Sw T Dw K,
    ∃ family : Mc_family_d (ZF.modelsKP NZ) w t c X r r Cf Q S₁ P T₁ J A F,
    (∀ z, (N).mem z d ↔ ∃ x, E.mem x BN ∧ Cr_rank_copy_d hZFC h e q j f z x) ∧
    ∀ L (sub : (N).MemberSubset L H),
      let Γ := bq_structure_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub
      let π := bq_realize_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub
      let val : Γ.Domain → E.Domain → Prop := fun s x => ∃ p,
        Wt_value_d I K bp_seed_l (π s) p ∧ Cr_rank_copy_d hZFC h e q j f p x
      Γ.Models ZF ∧
      (∀ s : Γ.Domain, ∃ x, E.mem x Y ∧ val s x) ∧
      (∀ s x, val s x → E.mem x Y) ∧
      (∀ s t x y, val s x → val t y → (s = t ↔ x = y) ∧ (Γ.mem s t ↔ E.mem x y)) ∧
      (∀ (ny : Nonempty {x // E.mem x Y}) {n} (φ : Formula 1 n), φ.FreeClosed →
        ∀ (ρ : Env Γ n) (τ : Env (rt_model_l Y ny) n),
          (∀ i, val (ρ.bound i) (τ.bound i).val) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ)) ∧
      ∃ V C₀ T₀ P₀ D₀ f₀,
        (∀ x, (N).mem x V ↔ (N).mem x r ∨ (N).mem x L) ∧ Et_flat_d I w c X r V C₀ T₀ P₀ D₀ f₀ ∧
        (∀ s x, val s x → ∃ p v, Rd_entry_d p v f₀ ∧ Cr_rank_copy_d hZFC h e q j f v x) ∧
        ∀ w₀, Cr_rank_copy_d hZFC h e q j f w w₀ → Acc E.mem w₀ →
          (∀ p v x, Rd_entry_d p v f₀ → Cr_rank_copy_d hZFC h e q j f v x → ∃ s, val s x) ∧
          ∃ E₁ q₁ Q₁ v R₁ C f₁ k,
            Et_quotient_d D₀ f₀ X R' E₁ q₁ Q₁ v R₁ ∧ Wc_iso_d Q₁ R₁ C f₁ ∧
            (N).IsSetInjectionFromTo I k C X ∧
            (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f₁ ∧ Rd_entry_d q x v) ∧
            (∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ p, Rd_entry_d p x f₀) ∧
            (L = H → ∀ g, (N).IsSetBijectionFromTo I g t H → (N).IsIncreasingOrdinalSequence I g t → C = X ∧
              ∀ x, E.mem x Y ↔ ∃ a p, ∃ s : Γ.Domain, Rd_entry_d a p k ∧
                Cr_rank_copy_d hZFC h e q j f a x ∧ Wt_value_d I K bp_seed_l (π s) p) := by
  dsimp only
  let kp := ZF.models_kpi_l NZ
  let ext := smem_ext_l I source.1 source.2 (Relative.ja_transitive_l S kp tc.1 level) NZ.1
  let ord := Relative.ja_ordinal_subset_l kp tc.1 ot level
  have reals : (N).MemberSubset r X := fun z hz => Relative.ja_seed_l S kp level z (tc.1 r tc.2.1 z hz)
  obtain_dep ⟨hwX,hrX,nx,zX,nspace,code,sX,sXS,all⟩ := rtSource
  obtain_dep ⟨Cw,Sw,T,Dw,K,weak⟩ := wsk_exists_l I NZ space.1 c (Relative.ja_seed_l S kp level r tc.2.1)
  obtain_dep ⟨Cf,Q,S₁,P₁,T₁,J',A,F,family⟩ := mc_family_exists_l NZ space.1 t c X r r
  have eq := tasks.unique_l NZ.1 (show Cr_task_domain_d I w r J' from
    ⟨Cf,Q,T₁,family.codes,family.params,family.labels,family.domain⟩)
  subst J'
  refine_pack ⟨Cw,Sw,T,Dw,K,Cf,Q,S₁,P₁,T₁,A,F,weak,family,?_,?_⟩
  · intro z
    constructor
    · intro hd
      have db := (rel.left d).mpr ⟨BN,copy⟩
      obtain_dep ⟨x,zx⟩ := (rel.left z).mp (tb d db z hd)
      exact ⟨x,(rel.compare z d x BN zx copy).2.mp hd,zx⟩
    · rintro ⟨x,hx,zx⟩
      exact (rel.compare z d x BN zx copy).2.mpr hx
  · intro L sub
    let Γ := bq_structure_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub
    let π := bq_realize_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub
    have gseed (a : {x // (N).mem x r} ⊕ {x // (N).mem x t}) : (N).mem (bp_seed_l a) X := by
      cases a with
      | inl a => exact reals a.val a.property
      | inr a => exact ord a.val a.property
    have total (s : Γ.Domain) := wt_value_total_l I (ZF.modelsKP NZ) space.1 weak bp_seed_l gseed (π s)
    have unique {s : Γ.Domain} {p r : (N).Domain} := wt_value_unique_l I NZ.1 weak.graph.1 bp_seed_l (π s) (x := p) (y := r)
    have elem := bq_relative_elementary_l NZ space.1 ot source (Relative.ja_transitive_l S kp tc.1 level)
        ord reals weak family bp ind sub hwX zX nspace code
    refine_pack ⟨elem.1,?_,?_,?_,?_,?_⟩
    · intro s
      obtain_dep ⟨p,hp,vp⟩ := total s
      obtain_dep ⟨x,px⟩ := (rel.left p).mp (within p hp)
      exact ⟨x,(layer x).mpr ⟨p,hp,px⟩,p,vp,px⟩
    · rintro s x ⟨p,vp,px⟩
      obtain_dep ⟨r,hr,vr⟩ := total s
      exact (layer x).mpr ⟨p,unique vr vp ▸ hr,px⟩
    · rintro s t x y ⟨p,vp,px⟩ ⟨r,vr,ry⟩
      have eq := wt_value_eq_l I NZ.1 weak.graph.1 bp_seed_l (π s) (π t) vp vr
      refine ⟨⟨fun h => (rel.compare p r x y px ry).1.mp (eq.mp (congrArg π h)),fun h =>
        bq_realize_injective_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub
          (eq.mpr ((rel.compare p r x y px ry).1.mpr h))⟩,?_⟩
      refine (bq_member_value_l NZ space.1 ot source.1 ord reals weak ext family bp ind sub s t).trans ⟨?_,?_⟩
      · rintro ⟨p',r',vp',vr',edge⟩
        obtain rfl := unique vp vp'
        obtain rfl := unique vr vr'
        exact (rel.compare p r x y px ry).2.mp ((source.2 _ _).mp edge).2.2
      · intro edge
        obtain_dep ⟨p',hp,vp'⟩ := total s
        obtain_dep ⟨r',hr,vr'⟩ := total t
        obtain rfl := unique vp vp'
        obtain rfl := unique vr vr'
        exact ⟨p,r,vp,vr,(source.2 _ _).mpr ⟨hp,hr,(rel.compare p r x y px ry).2.mpr edge⟩⟩
    · intro ny n φ closed ρ τ chart
      let X₀ := rt_model_l X nx
      let Y₀ := rt_model_l Y ny
      let V (p : X₀.Domain) (x : Y₀.Domain) := Cr_rank_copy_d hZFC h e q j f p.val x.val
      obtain_dep ⟨p,hp⟩ := wt_collect_l (fun i => chart i)
      have belongs i : (N).mem (p i) X := by
        obtain_dep ⟨q,hq,vq⟩ := total (ρ.bound i)
        exact unique vq (hp i).1 ▸ hq
      let σ : Env X₀ n := ⟨fun i => ⟨p i,belongs i⟩,fun _ => ⟨r,hrX⟩⟩
      have lx (a : X₀.Domain) : ∃ y, V a y := by
        obtain_dep ⟨x,ax⟩ := (rel.left a.val).mp (within a.val a.property)
        exact ⟨⟨x,(layer x).mpr ⟨a.val,a.property,ax⟩⟩,ax⟩
      have ly (x : Y₀.Domain) : ∃ a, V a x := by
        obtain_dep ⟨p,hp,px⟩ := (layer x.val).mp x.property
        exact ⟨⟨p,hp⟩,px⟩
      have mem {a b : X₀.Domain} {x y : Y₀.Domain} (ax : V a x) (by₀ : V b y) :
          X₀.mem a b ↔ Y₀.mem x y := (rel.compare _ _ _ _ ax by₀).2
      exact (elem.2 φ closed ρ σ (fun i => (hp i).1)).trans (pc_formula_l V lx ly mem φ closed σ τ (fun i => (hp i).2))
    · obtain_dep ⟨V,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP NZ) r L
      have rv : (N).MemberSubset r V := fun x hx => (union x).mpr (Or.inl hx)
      have lv : (N).MemberSubset L V := fun x hx => (union x).mpr (Or.inr hx)
      have hV : (N).MemberSubset V X := fun x hx => ((union x).mp hx).elim (reals x)
        (fun hy => ord x (hHκ x (sub x hy)))
      obtain_dep ⟨C₀,T₀,P₀,D₀,f₀,flat⟩ := et_flat_exists_l I NZ space.1 c weak.point hV
      refine_pack ⟨V,C₀,T₀,P₀,D₀,f₀,union,flat,?_,?_⟩
      · rintro s x ⟨v,sv,vx⟩
        obtain_dep ⟨t,eq⟩ := Quotient.exists_rep s
        have tv : Wt_eval_d I K bp_seed_l (St_realize_m I t.val) v :=
          show Wt_value_d I K bp_seed_l (π (Quotient.mk _ t)) v from eq.symm ▸ sv
        obtain_dep ⟨p,pv,_⟩ := bq_flat_l NZ space.1 ot source (Relative.ja_transitive_l S kp tc.1 level)
          ord reals weak flat rv lv hwX zX nspace t tv
        exact ⟨p,v,pv,vx⟩
      · intro w₀ ww acc
        have std := Cr_rank_iso_d.omega_standard_l hZFC h rel tb space.1 ww acc
        have tr := Relative.ja_transitive_l S kp tc.1 level
        have lκ : (N).MemberSubset L t := fun x hx => hHκ x (sub x hx)
        have reverse p v (pv : Rd_entry_d p v f₀) : ∃ s : Γ.Domain, Wt_value_d I K bp_seed_l (π s) v := by
          obtain_dep ⟨s,sv⟩ := bq_reverse_l NZ space.1 source tr weak flat (fun x hx => (union x).mp hx) lκ std pv
          exact ⟨Quotient.mk _ s,sv⟩
        refine ⟨fun p v x pv vx => (reverse p v pv).imp (fun _ sv => ⟨v,sv,vx⟩),?_⟩
        obtain_dep ⟨E₁,q₁,Q₁,v,R₁,quo⟩ := et_quotient_exists_l NZ (fn0_of_function_l (ZF.modelsKP NZ) flat.graph) R'
        obtain_dep ⟨C,f₁,k,iso,kf,chart,range,km,nc,zC,kElem⟩ := bq_collapse_l NZ
          space.1 ot source tr ord reals weak family bp ind sub lκ hwX zX nspace code std flat union quo
        refine_pack ⟨E₁,q₁,Q₁,v,R₁,C,f₁,k,quo,iso,kf,chart,range,?_⟩
        intro eq g en inc
        have fix := (er_real_seed_l NZ tc space.1 (fun x hx => fn0_of_function_l (ZF.modelsKP NZ) ((space.2 x).mp hx))
          tr iso.transitive hwX weak.point zX nspace kf km kElem std
          (fun x hx => (range x).mpr (flat.seed_l NZ space.1 source tr (rv x hx)))).1
        have cut x : (N).mem x t ↔ (N).mem x X ∧ (N).IsOrdinal x :=
          ⟨fun hx => ⟨ord x hx,ot.mem hx⟩,fun h => ZF.v_ordinal_height_l NZ rank h.2 (within x h.1)⟩
        have sEq : (⟨S,kf.1.output_mem_of_pairMember fix⟩ : (rt_model_l X nx).Domain) = sX := Subtype.ext sXS.symm
        obtain_dep ⟨α,oa,cutC,lev⟩ := er_relative_cut_l NZ iso.transitive zC zX kf.1 kElem fix (sEq.symm ▸ all)
        have hα := er_height_l NZ kf km (fun _ _ => er_ordinal_l NZ iso.transitive tr kf.1 kElem)
          ot oa cutC cut en.1.1 inc hHκ (fun x hx => (range x).mpr (flat.seed_l NZ space.1 source tr (lv x (eq.symm ▸ hx))))
        have lev : Relative.Ja_value_d S t C := hα ▸ lev
        have eCX := Relative.ja_value_unique_l S kp lev level
        refine ⟨eCX,fun x => (layer x).trans ⟨?_,?_⟩⟩
        · rintro ⟨a,ha,ax⟩
          obtain_dep ⟨p,_,ap⟩ := kf.1.2.2 a (eCX.symm ▸ ha)
          obtain_dep ⟨u,up⟩ := (range p).mp ⟨a,ap⟩
          obtain_dep ⟨s,sp⟩ := reverse u p up
          exact_pack ⟨a,p,s,ap,ax,sp⟩
        · rintro ⟨a,p,_,ap,ax,_⟩
          exact ⟨a,eCX ▸ kf.1.input_mem_of_pairMember ap,ax⟩

/-- 若外层的实际标准项值低于分隔点，则同一个值已由极限模型中较早的标准项解释。 -/
theorem cr_limit_em_sh30_l {e : M.Domain → E.Domain} {q j f D : E.Domain}
    {b w r t S X c H g R' U C Q T J K β γ : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (level : Relative.Ja_value_d S t X) (tc : Tc_d (M := N) r S)
    (source : Smem_d I c X R') (space : Baire_d I w r)
    (weak : Wsk_d I w c X r C Q T J K)
    (ind : Mc_indiscernible_d I w c X r r H)
    (measure : LargeCardinal.Nm_measure_d t U) (large : (N).mem H U)
    (enum : (N).IsSetBijectionFromTo I g t H) (inc : (N).IsIncreasingOrdinalSequence I g t)
    (lim : (N).IsLimitOrdinal β) (hβ : (N).mem β t) (cut : Rd_entry_d β γ g)
    {u : Wt_carrier_l I (T := T) K (bp_seed_l (B := r) (κ := t))}
    (std : Bq_image_d I (ω := w) (L := H) K u)
    {α₀ γ₀ : E.Domain} (below : E.mem α₀ γ₀)
    (value : ∃ α, Wt_value_d I K bp_seed_l u α ∧ Cr_rank_copy_d hZFC h e q j f α α₀)
    (sep : Cr_rank_copy_d hZFC h e q j f γ γ₀) :
    ∃ L, Bp_initial_d I g β L ∧ Bq_image_d I (ω := w) (L := L) K u := by
  let kp := ZF.models_kpi_l NZ
  have ot := inc.1.1.1
  have ord := Relative.ja_ordinal_subset_l kp tc.1 ot level
  have reals : (N).MemberSubset r X := fun z hz => Relative.ja_seed_l S kp level z (tc.1 r tc.2.1 z hz)
  obtain_dep ⟨L,_,initial,_,_,_,_⟩ := bp_initial_exists_l I NZ lim.1 (ot.transitive β hβ) enum.1.1 inc
  obtain_dep ⟨α,v,copy⟩ := value
  have old := (rel.compare α γ α₀ γ₀ copy sep).2.mpr below
  exact ⟨L,initial,Bq_image_d.sh30_l NZ space.1 ot lim hβ source
    (Relative.ja_transitive_l S kp tc.1 level) ord reals weak measure large ind enum inc cut initial std old v⟩

/-- 由低塔极限中同一枚举构造实际内部项商。任一商值在外层坍塌中低于分隔点时，
    该商类在原内部项域中已有支撑完全属于较早初段的代表。 -/
theorem cr_limit_em_internal_sh30_l {e : M.Domain → E.Domain} {q j f D : E.Domain}
    {b w r t S X c H g R' U : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (level : Relative.Ja_value_d S t X) (tc : Tc_d (M := N) r S)
    (source : Smem_d I c X R')
    (space : Baire_d I w r) (measure : LargeCardinal.Nm_measure_d t U) (large : (N).mem H U)
    (ready : Ep_ready_d I w t c X r r H)
    (en : (N).IsSetBijectionFromTo I g t H) (inc : (N).IsIncreasingOrdinalSequence I g t)
    (within : (N).MemberSubset X b) :
    ∃ V C T P A F K J Q v R,
      (∀ x, (N).mem x V ↔ (N).mem x r ∨ (N).mem x H) ∧
      Et_flat_d I w c X r V C T P A F ∧ Et_quotient_d A F X R' K J Q v R ∧
      (∀ a x, Rd_entry_d a x v → ∃ y, Cr_rank_copy_d hZFC h e q j f x y) ∧
      (∀ a a' x x' y y', Rd_entry_d a x v → Rd_entry_d a' x' v →
        Cr_rank_copy_d hZFC h e q j f x y → Cr_rank_copy_d hZFC h e q j f x' y' →
        (a = a' ↔ y = y') ∧ (Rd_entry_d a a' R ↔ E.mem y y')) ∧
      ∀ β, (N).IsLimitOrdinal β → (N).mem β t → ∃ (L γ : (N).Domain) (γ₀ : E.Domain),
        Bp_initial_d I g β L ∧ Rd_entry_d β γ g ∧ Cr_rank_copy_d hZFC h e q j f γ γ₀ ∧
        ∀ a x x₀, Rd_entry_d a x v → Cr_rank_copy_d hZFC h e q j f x x₀ → E.mem x₀ γ₀ →
          ∃ s l p, KPair_d (N) s l p ∧ Rd_entry_d s a J ∧ Rd_entry_d s x F ∧
            ∀ i y, Rd_entry_d i y p → (N).mem y r ∨ (N).mem y L := by
  let kp := ZF.modelsKP NZ
  let kpi := ZF.models_kpi_l NZ
  have ot := inc.1.1.1
  have subH := measure.ultra.1.1 H large
  have lim : (N).IsLimitOrdinal t := ⟨ot, (measure.ultra.2.1 H large).imp fun x hx => subH x hx,
    fun α ha => (LargeCardinal.nm_large_unbounded_l NZ ot measure.ultra measure.nonprincipal
      measure.complete large α ha).imp fun y hy => ⟨subH y hy.1,hy.2⟩⟩
  have ord := Relative.ja_ordinal_subset_l kpi tc.1 ot level
  have reals : (N).MemberSubset r X := fun z hz => Relative.ja_seed_l S kpi level z (tc.1 r tc.2.1 z hz)
  obtain_dep ⟨V,seeds⟩ := KP.exists_unionOfTwo kp r H
  have uX := Relative.ja_seed_l S kpi level r tc.2.1
  obtain_dep ⟨C,T,P,A,F,terms⟩ := et_flat_exists_l I NZ space.1 c uX
    (fun x hx => ((seeds x).mp hx).elim (reals x) (fun h => ord x (subH x h)))
  obtain_dep ⟨C₀,T₀,A₀,o,p,W₀,codes,labels,alphabet,words,hom⟩ := ready
  have cEq := scode_unique_l I NZ.1 codes terms.codes
  subst C₀
  have tEq := NZ.1.eq_of_same_members T₀ T (fun x => (labels x).trans (terms.labels x).symm)
  subst T₀
  obtain_dep ⟨K,J,Q,v,R,quotient⟩ := et_quotient_exists_l NZ (fn0_of_function_l kp terms.graph) R'
  refine_pack ⟨V,C,T,P,A,F,K,J,Q,v,R,seeds,terms,quotient,?_,?_,?_⟩
  · intro a x ax
    exact (rel.left x).mp (within x (quotient.values.bound_l ax).2)
  · intro a a' x x' y y' ax ax' xy xy'
    have cmp := rel.compare x x' y y' xy xy'
    have eq : a = a' ↔ x = x' := ⟨fun h => (fn0_function_l kp quotient.values).1.2 a x x' ax (h.symm ▸ ax'),
      fun h => quotient.injective a a' x ax (h.symm ▸ ax')⟩
    exact ⟨eq.trans cmp.1,(quotient.atoms a a' x x' ax ax').trans ((source.2 x x').trans
      ⟨fun h => cmp.2.mp h.2.2,fun h => ⟨(quotient.values.bound_l ax).2,
        (quotient.values.bound_l ax').2,cmp.2.mpr h⟩⟩)⟩
  · intro β limβ hβ
    obtain_dep ⟨γ,hγ,cut⟩ := en.1.1.2.2 β hβ
    obtain_dep ⟨L,_,init,_,_,_,_⟩ := bp_initial_exists_l I NZ limβ.1 (ot.transitive β hβ) en.1.1 inc
    obtain ⟨γ₀,γcopy⟩ := (rel.left γ).mp (within γ (ord γ (subH γ hγ)))
    refine_pack ⟨L,γ,γ₀,init,cut,γcopy,?_⟩
    intro a x x₀ ax xcopy below
    exact quotient.sh30_internal_l NZ terms space.1 lim limβ hβ measure large alphabet words hom
      seeds en inc cut init ((rel.compare x γ x₀ γ₀ xcopy γcopy).2.mpr below) ax

/-- 低塔极限中实际蓝图的同一项域产生正则短长度的序数坍塌；其 club 也进入外层坍塌。 -/
theorem cr_limit_em_internal_height_l {e : M.Domain → E.Domain} {q j f D : E.Domain}
    {b w r t S X c H g R' U δ μ : (N).Domain}
    (z : E.Models ZF) (rel : Cr_rank_iso_d hZFC h e q j f D b) (trD : E.TransitiveSet D)
    (level : Relative.Ja_value_d S t X) (tc : Tc_d (M := N) r S)
    (source : Smem_d I c X R') (space : Baire_d I w r)
    (rank : V_d I t b) (within : (N).MemberSubset X b)
    (above : (N).mem w δ) (reg : (N).IsRegularCardinal I δ) (hδ : (N).mem δ t)
    (hμ : (N).mem μ δ) (small : (N).CardinalLessOrEqual I r μ)
    (measure : LargeCardinal.Nm_measure_d t U) (large : (N).mem H U)
    (ready : Ep_ready_d I w t c X r r H)
    (en : (N).IsSetBijectionFromTo I g t H) (inc : (N).IsIncreasingOrdinalSequence I g t) :
    ∃ (K : (N).Domain) (δ' K' : E.Domain), Ep_height_d I w δ g c X r r R' K ∧
      Cr_rank_copy_d hZFC h e q j f δ δ' ∧ Cr_rank_copy_d hZFC h e q j f K K' ∧
      E.IsOrdinal δ' ∧ Oc_club_d δ' K' ∧
      ∀ x, E.mem x K' ↔ ∃ p, (N).mem p K ∧ Cr_rank_copy_d hZFC h e q j f p x := by
  let kp := ZF.models_kpi_l NZ
  have ot := inc.1.1.1
  have sub := Relative.ja_ordinal_subset_l kp tc.1 ot level
  have tr := Relative.ja_transitive_l S kp tc.1 level
  have base : (N).MemberSubset r X := fun z hz => Relative.ja_seed_l S kp level z (tc.1 r tc.2.1 z hz)
  have hu := Relative.ja_seed_l S kp level r tc.2.1
  have top ht := KP.mem_irrefl_d (ZF.modelsKP NZ) t (ZF.v_ordinal_height_l NZ rank ot (within t ht))
  obtain_dep ⟨K,height⟩ := ep_height_l NZ space.1 ot above reg (ot.transitive δ hδ)
    hμ small source tr sub top base hu measure large ready en inc
  have club : Oc_club_d δ K := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,club,_⟩ := height
    exact club
  have δb := ZF.v_ordinal_mem_l I NZ rank hδ
  have Kb := v_subset_mem_l I rank δb club.1.1
  obtain ⟨δ',δcopy⟩ := (rel.left δ).mp δb
  obtain_dep ⟨K',Kcopy⟩ := (rel.left K).mp Kb
  have δD := (rel.right δ').mpr ⟨δ,δcopy⟩
  have KD := (rel.right K').mpr ⟨K,Kcopy⟩
  have trb := v_transitive_l I rank
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨δ,δb⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨δ',δD⟩⟩
  let σ : Env (N) 2 := ⟨Fin.cases δ (fun _ => K),fun _ => δ⟩
  let τ : Env E 2 := ⟨Fin.cases δ' (fun _ => K'),fun _ => δ'⟩
  let φ : Formula 1 2 := oc_club_m (.bound 0) (.bound 1)
  have delta := oc_club_delta_l (.bound 0 : Term 2) (.bound 1)
  have raw := (oc_club_sat_l σ (.bound 0) (.bound 1)).mpr club
  have club' : Oc_club_d δ' K' := (oc_club_sat_l τ (.bound 0) (.bound 1)).mp
    ((rel.delta_l hZFC h trb trD nb nd φ (oc_club_m_freeClosed _ _ rfl rfl) delta
      σ τ (Fin.cases δcopy (fun _ => Kcopy))).mp raw)
  have δo := (rel.ordinal_l hZFC h (ZF.modelsKP z) trb trD δcopy).mp reg.1.1
  refine_pack ⟨K,δ',K',height,δcopy,Kcopy,δo,club',fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨p,pcopy⟩ := (rel.right x).mp (trD K' KD x hx)
    exact ⟨p,(rel.compare p K x K' pcopy Kcopy).2.mpr hx,pcopy⟩
  · rintro ⟨p,hp,pcopy⟩
    exact (rel.compare p K x K' pcopy Kcopy).2.mp hp

/-- 把 SH31 已有实际项商的整层坍塌送入外层。每个外层成员都来自同一个原蓝图的一个标准项，
    且原 club 枚举逐点读取这张坍塌图。 -/
theorem cr_limit_em_sh31_layer_l {e : M.Domain → E.Domain} {q j f D w₀ : E.Domain}
    {b w r t S X c H g R' δ K₀ J d Cw Sw T Dw K Cf Q S₁ P₁ Tf A F : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j f D b) (tb : (N).TransitiveSet b) (trD : E.TransitiveSet D)
    (within : (N).MemberSubset X b) (level : Relative.Ja_value_d S t X) (tc : Tc_d (M := N) r S)
    (ot : (N).IsOrdinal t) (hδ : (N).mem δ t) (above : (N).mem w δ)
    (source : Smem_d I c X R') (space : Baire_d I w r)
    (weak : Wsk_d I w c X r Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP NZ) w t c X r r Cf Q S₁ P₁ Tf J A F)
    (bp : Bp_set_d I w c X r r H J d) (ind : Mc_indiscernible_d I w c X r r H)
    (en : (N).IsSetFunctionFromTo I g t H) (hH : (N).MemberSubset H t)
    (hwX : (N).mem w X) {nx : Nonempty {x // (N).mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (nspace : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,hwX⟩ : (rt_model_l X nx).Domain) ⟨r,weak.point⟩)
    (code : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨r,weak.point⟩ : (rt_model_l X nx).Domain) x)
    (sX : (rt_model_l X nx).Domain) (sXS : sX.val = S) (all : ∀ x, Relative.La_d sX x)
    (wcopy : Cr_rank_copy_d hZFC h e q j f w w₀) (acc : Acc E.mem w₀)
    (height : Ep_height_d I w δ g c X r r R' K₀) :
    ∃ (C L V C₀ T₁ P₀ A₀ f₀ E₀ q₀ Q₀ v R₀ u k j₀ : (N).Domain) (C' : E.Domain),
      Cr_rank_copy_d hZFC h e q j f C C' ∧ Relative.Ja_value_d S δ C ∧
      Bp_initial_d I g δ L ∧ Et_flat_d I w c X r V C₀ T₁ P₀ A₀ f₀ ∧
      Et_quotient_d A₀ f₀ X R' E₀ q₀ Q₀ v R₀ ∧ Wc_iso_d Q₀ R₀ C u ∧
      (N).IsSetInjectionFromTo I k C X ∧
      (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a u ∧ Rd_entry_d q x v) ∧
      (∀ i a, Rd_entry_d i a j₀ ↔ (N).mem i δ ∧ ∃ x, Rd_entry_d i x g ∧ Rd_entry_d a x k) ∧
      (N).IsSetBijectionFromTo I j₀ δ K₀ ∧ (N).IsNormalOrdinalSequence I j₀ δ ∧ Oc_club_d δ K₀ ∧
      (∀ x, E.mem x C' ↔ ∃ a p, ∃ s : Bq_term_m I w r t T L,
        Cr_rank_copy_d hZFC h e q j f a x ∧ Rd_entry_d a p k ∧
        Wt_eval_d I K bp_seed_l (St_realize_m I s.val) p) ∧
      ∃ c₀ R₁, Smem_d I c₀ C R₁ ∧ Bp_set_d I w c₀ C r r K₀ J d ∧ Mc_indiscernible_d I w c₀ C r r K₀ := by
  have std := Cr_rank_iso_d.omega_standard_l hZFC h rel tb space.1 wcopy acc
  obtain_dep ⟨L,V,C₀,T₁,P₀,A₀,f₀,E₀,q₀,Q₀,v,R₀,C,u,k,j₀,init,flat,quo,iso,lev,kf,chart,onto,jb,normal,club,enum,c₀,R₁,hC,bp',ind',_⟩ :=
    height.relative_collapse_l NZ level tc ot space.1 (fun x hx => fn0_of_function_l (ZF.modelsKP NZ) ((space.2 x).mp hx))
      source weak family bp ind en hH
      ((ot.mem hδ).transitive w above) hwX zX nspace code sX sXS all std
  have Cb := within C (Relative.ja_mem_l S (ZF.models_kpi_l NZ) hδ lev level)
  obtain_dep ⟨C',CC'⟩ := (rel.left C).mp Cb
  refine_pack ⟨C,L,V,C₀,T₁,P₀,A₀,f₀,E₀,q₀,Q₀,v,R₀,u,k,j₀,C',CC',lev,init,flat,quo,iso,kf,chart,enum,jb,normal,club,
    fun x => ?_,c₀,R₁,hC,bp',ind'⟩
  constructor
  · intro hx
    obtain_dep ⟨a,ax⟩ := (rel.right x).mp (trD C' ((rel.right C').mpr ⟨C,CC'⟩) x hx)
    obtain_dep ⟨p,s,ap,sv⟩ := (onto a).mp ((rel.compare a C x C' ax CC').2.mpr hx)
    exact_pack ⟨a,p,s,ax,ap,sv⟩
  · rintro ⟨a,p,_,ax,ap,_⟩
    exact (rel.compare a C x C' ax CC').2.mp (kf.1.input_mem_of_pairMember ap)

end YesMetaZFC.SetTheory.Stationary
