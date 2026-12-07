import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.SetTheory.Stationary.CountableSharpPredicate
import YesMetaZFC.Model.Forcing.Ground.AtomicImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinLowImage
import YesMetaZFC.Model.Forcing.Truth.PredicateEvaluation

/-! # 同一实际小泛型下强目标的秩与谓词 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

private noncomputable def cr_target_hit_m (ω H B F : Term 5) : Formula 1 5 := set[5] ⟪∃ t p a d,
  p ∈ ⌜H⌝ₛ ∧ a ∈ ⌜B⌝ₛ ∧ ⌜kpair0_m⌝ₚ(a,⌜ω⌝ₛ,d) ∧
  ⌜kpair0_m⌝ₚ(d,t,p) ∧ ⌜rd_entry0_m⌝ₚ(t,⌜(.bound 0 : Term 5)⌝ₛ,⌜F⌝ₛ)⟫
derive_free_closed cr_target_hit_m

private noncomputable def cr_pred_congr_m : Formula 1 4 :=
  .forallE (.forallE (.forallE (.forallE (.imp
    (.conj (wd_budget_m (.bound 7) (.bound 3) (.bound 1))
      (spred_core_l (source_core_l (.conj
        (below_m (.bound 6) (.bound 5) (.bound 4) .newest (.bound 1))
        (.conj (eq_force_m (.bound 6) (.bound 5) (.bound 4) .newest (.bound 3) (.bound 2))
          (.conj (name_m (.bound 6) (.bound 3)) (name_m (.bound 6) (.bound 2))))))))
    (wd_budget_m (.bound 7) (.bound 2) .newest)))))

private theorem cr_pred_congr_closed_l : cr_pred_congr_m.FreeClosed := by
  exact ⟨⟨wd_budget_m_freeClosed _ _ _ rfl rfl rfl,spred_core_closed_l _ (source_core_closed_l _
    ⟨below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
      name_m_freeClosed _ _ rfl rfl,name_m_freeClosed _ _ rfl rfl⟩)⟩,wd_budget_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem cr_pred_congr_sat_l (ZF₀ : M.Models ZF) {X A c R : M.Domain} (xt : M.TransitiveSet X)
    (s : Spred_d (kp_pair_l (ZF.modelsKP ZF₀)) c X A R)
    (ω Q T z : (smdl_structure_l (kp_pair_l (ZF.modelsKP ZF₀)) (R := R) s.1.2.1).Domain) :
    let N := rt_model_l X ⟨ω⟩
    Formula.satisfies ⟨fun j => [z,T,Q,ω].get j,fun _ => ω⟩ cr_pred_congr_m ↔
    ∀ t s p q : N.Domain, Wd_budget_d A ω.val t.val p.val → Below_d N Q T z q p →
      Eq_force_d N Q T z q t s → Name_d N Q t → Name_d N Q s → Wd_budget_d A ω.val s.val q.val := by
  let J := kp_pair_l (ZF.modelsKP ZF₀)
  let nr : Nonempty {x // M.mem x X} := ⟨ω⟩
  let N := rt_model_l X nr
  have pure {n} (φ : Formula 1 n) (ρ : Env (smdl_structure_l J (R := R) s.1.2.1) n) :
      Formula.satisfies ρ (spred_core_l (source_core_l φ)) ↔
        Formula.satisfies (⟨ρ.bound,ρ.free⟩ : Env N n) φ :=
    (spred_core_sat_l J (ZF.modelsKP ZF₀) s nr _ ⟨ρ.bound,ρ.free⟩).trans (source_core_sat_l _ _)
  simp only [cr_pred_congr_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff,wd_budget_sat_l ZF₀ xt s,pure,below_sat_l N (rt_model_ext_l ZF₀.1 xt nr),
    eq_force_sat_l N (rt_model_ext_l ZF₀.1 xt nr),name_sat_l N (rt_model_ext_l ZF₀.1 xt nr)]
  exact ⟨fun h t s p q a b c d e => h t s p q ⟨a,b,c,d,e⟩,fun h t s p q p₀ =>
    h t s p q p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2.1 p₀.2.2.2.2⟩

/-- 同一泛型给出实际强目标、完整窗口和两边的原名字求值图。
    地面强嵌入提升为扩张内部的函数图，保留临界点、纯隶属初等性、
    像上的谓词真值及整个窗口中的谓词一致性。 -/
theorem cr_woodin_target_l {ω δ X θ V₀ Q T z b : M.Domain}
    (hw : M.IsOmega ω) (wd : Woodin_d I δ) (rank : V_d I δ X)
    (θδ : M.mem θ δ) (r₀ : V_d I θ V₀)
    (q₀ : M.mem Q V₀) (t₀ : M.mem T V₀) (z₀ : M.mem z V₀) (O : Cond_order_d M Q T z)
    {G : M.Domain → Prop} (g : Generic_d M Q T z G) (gb : G b)
    (e : M.Domain → (extension_l M Z Q T z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z Q T z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M Q T z G t (e a))
    {A : (extension_l M Z Q T z G).Domain} :
    let E := extension_l M Z Q T z G
    let ZE := preserves_zf_l O Z g
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ D κ, M.MemberSubset D X ∧ M.mem θ κ ∧ M.mem κ δ ∧
      ∀ ν, M.mem ν δ → ∃ L V R N S B i k, M.mem L δ ∧ M.mem κ L ∧ M.mem ν L ∧
        M.IsRegularCardinal I L ∧ M.IsStrongLimitCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d Z ω κ L X R D V N S B i k ∧
        ∃ W Y U F : E.Domain, V_d J (e L) W ∧ E.TransitiveSet Y ∧ E.MemberSubset W Y ∧
          (∀ U, V_d J (e δ) U → E.MemberSubset Y U) ∧ E.MemberSubset (e δ) Y ∧
          (∀ x, E.mem x U ↔ E.mem x Y ∧ ∃ t p, Entry_d E (e t) x F ∧ G p ∧ Wd_budget_d B ω t p) ∧
          (∀ x, E.mem x W → (E.mem x A ↔ E.mem x U)) ∧
          (∀ x, E.mem x Y ↔ ∃ t, M.mem t N ∧ Qval_d M Q T z G t x ∧ Entry_d E (e t) x F) ∧
          ∃ X' j : E.Domain, V_d J (e δ) X' ∧ E.IsSetInjectionFromTo J j X' Y ∧
            Wd_crit_d J X' j (e κ) (e k) ∧
            (∀ x y, Entry_d E x y j → (E.mem x A ↔ E.mem y U)) ∧
            ∀ (nx : Nonempty {x // E.mem x X'}) (ny : Nonempty {x // E.mem x Y}),
              ∃ f : (rt_model_l X' nx).Domain → (rt_model_l Y ny).Domain,
                @Pe_d (rt_model_l X' nx) (rt_model_l Y ny) f ∧
                (∀ a, Entry_d E a.val (f a).val j) ∧
                ∀ {n} (φ : Pf_formula n), φ.FreeClosed →
                  ∀ ρ : Env (pf_expand_l (rt_model_l X' nx) (fun a => E.mem a.val A)) n,
                    Pf_sat_d ρ φ ↔ Pf_sat_d
                      (@image_env_l (pf_expand_l (rt_model_l X' nx) (fun a => E.mem a.val A))
                        (pf_expand_l (rt_model_l Y ny) (fun a => E.mem a.val U)) f n ρ) φ := by
  let E := extension_l M Z Q T z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  have w := wd
  obtain_dep ⟨_,_,_,_,rδ,sδ,_,_⟩ := w
  have eg a := (gval_check_map_l O Z g gb e ec a (e a)).mpr rfl
  obtain_dep ⟨H,hits,_⟩ := g.value_set_l Z O e eg
  obtain_dep ⟨D,κ,sub,θκ,κδ,⟨σ,σA,ground⟩,family⟩ := cr_woodin_predicate_l CM hw wd rank θδ r₀ q₀ O g gb e ei ef ec A
  refine_pack ⟨D,κ,sub,θκ,κδ,fun ν νδ => ?_⟩
  obtain_dep ⟨L,R,V,N,S,B,i,k,Lδ,κL,νL,rL,sL,rV,strong,names,read⟩ := family ν νδ
  obtain_dep ⟨c,d,mX,mN,map,zX,zN⟩ := strong.models
  let N₀ := smdl_structure_l I (R := S) mN.1.2.1
  let ZN := ZFC.models_zf_l (zN.native_l I Z hw)
  have θL := rL.isCardinal.1.transitive κ κL θ θκ
  have low := ZF.v_mono_l I Z r₀ rV (rL.isCardinal.1.transitive.memberSubset θL)
  let Q' : N₀.Domain := ⟨Q,strong.cover Q (low Q q₀)⟩
  let T' : N₀.Domain := ⟨T,strong.cover T (low T t₀)⟩
  let z' : N₀.Domain := ⟨z,strong.cover z (low z z₀)⟩
  have ni : Function.Injective (Subtype.val : N₀.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I mN strong.transitive
  have ON : Cond_order_d N₀ Q' T' z' := image_cond_order_reflect_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf O
  obtain_dep ⟨Y,F,j,Yt,ji,jY,jf,vals,table⟩ := local_ground_extension_l Z mN strong.transitive ZN ON g e ei ef eg
  have nName {t : M.Domain} (tV : M.mem t V) (nt : Name_d M Q t) :
      Name_d N₀ Q' ⟨t,strong.cover t tV⟩ := by
    obtain_dep ⟨P,pV,tP,pS⟩ := np_small_support_l Z rV rL.isLimitOrdinal tV nt
    let P' : N₀.Domain := ⟨P,strong.cover P pV⟩
    exact ⟨P',(image_member_l Subtype.val ni nf).mp tP,
      (image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf).mpr pS⟩
  have into {t : M.Domain} (tV : M.mem t V) {x : E.Domain} (tx : Qval_d M Q T z G t x) :
      E.mem x Y ∧ Entry_d E (e t) x F := by
    let t' : N₀.Domain := ⟨t,strong.cover t tV⟩
    obtain_dep ⟨y,ty⟩ := name_value_l (R := T') (z := z') (U := G ∘ Subtype.val) (nName tV (qval_name_l tx))
    have yx := qval_unique_l (vals t' y ty) tx
    exact ⟨(jY x).mpr ⟨y,yx⟩,(table t x).mpr ⟨t',y,rfl,ty,tx,yx⟩⟩
  have ord {a} (oa : M.IsOrdinal a) := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z g) oa
  obtain_dep ⟨W,rW⟩ := ZF.v_exists_l J ZE (ord rL.isCardinal.1)
  have window x (xW : E.mem x W) : E.mem x Y :=
    (names W rW x xW).elim fun _ h => (into h.1 h.2).1
  have reads x : E.mem x Y ↔ ∃ t, M.mem t N ∧ Qval_d M Q T z G t x ∧ Entry_d E (e t) x F := by
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (jY x).mp hx
      obtain_dep ⟨t,_,ty⟩ := value_name_l y
      have eval := vals t y ty
      exact ⟨t.val,t.property,eval,(table _ _).mpr ⟨t,y,rfl,ty,eval,rfl⟩⟩
    · rintro ⟨t,_,_,edge⟩
      obtain_dep ⟨_,y,_,_,_,yx⟩ := (table _ _).mp edge
      exact (jY x).mpr ⟨y,yx⟩
  have high U (rU : V_d J (e δ) U) x (hx : E.mem x Y) : E.mem x U := by
    obtain_dep ⟨t,tN,tx,_⟩ := (reads x).mp hx
    exact name_value_rank_l Z rank O g gb e ei ef ec rU (strong.bounded t tN) tx
  have allord x (hx : E.mem x (e δ)) : E.mem x Y := by
    obtain ⟨a,aδ,rfl⟩ := (ef δ x).mp hx
    have ao := rδ.isCardinal.1.mem aδ
    have hXa := ZF.v_ordinal_mem_l I Z rank aδ
    have aN := map.ordinal_mem_l Z hw (v_transitive_l I rank) strong.transitive mX mN hXa ao
    let a' : N₀.Domain := ⟨a,aN⟩
    let b' : N₀.Domain := ⟨b,strong.cover b (v_transitive_l I rV Q (low Q q₀) b (g.proper b gb).1)⟩
    have bQ : N₀.mem b' Q' := (image_member_l Subtype.val ni nf).mp (g.proper b gb).1
    obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l N₀ ZN bQ a'
    obtain_dep ⟨y,ty⟩ := name_value_l (R := T') (z := z') (U := G ∘ Subtype.val) nt
    have ct' := image_check_l Subtype.val ni nf (ZF.modelsKP ZN) Z.1 ct
    exact (jY _).mpr ⟨y,qval_unique_l (vals t y ty) (ec a t.val ct')⟩
  let ρ : Env E 4 := ⟨fun a => [e ω,H,e B,F].get a,fun _ => F⟩
  let φ : UnarySchema 4 := { code := closedₛ cr_target_hit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) }
  obtain_dep ⟨U,us⟩ := ZF.separation_exists_d ZE φ ρ Y
  have spec x : E.mem x U ↔ E.mem x Y ∧ ∃ t p a d, E.mem p H ∧ E.mem a (e B) ∧
      KPair_d E a (e ω) d ∧ KPair_d E d t p ∧ Entry_d E t x F := by
    rw [us x]
    simp only [schema_read, φ,cr_target_hit_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,kpair0_sat_l ZE.1,rd_entry0_sat_l ZE.1]
    rfl
  have uspec x : E.mem x U ↔ E.mem x Y ∧ ∃ t p, Entry_d E (e t) x F ∧ G p ∧ Wd_budget_d B ω t p := by
    rw [spec]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨t,p,a,d,pH,aB,pair₁,pair₂,edge⟩
      obtain ⟨a,ha,rfl⟩ := (ef B a).mp aB
      obtain_dep ⟨w,d,wd,ew,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZE.1 e ei ef pair₁
      have ew' := ei ew
      subst w
      obtain_dep ⟨t,p,tp,rfl,rfl⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZE.1 e ei ef pair₂
      obtain_dep ⟨q,gq,qp⟩ := (hits _).mp pH
      exact_pack ⟨t,p,edge,ei qp ▸ gq,a,d,ha,wd,tp⟩
    · rintro ⟨t,p,edge,gp,a,d,aB,ad,dp⟩
      exact_pack ⟨e t,e p,e a,e d,(hits _).mpr ⟨p,gp,rfl⟩,(image_member_l e ei ef).mpr aB,
        image_kpair_l e ef ad,image_kpair_l e ef dp,edge⟩
  have pred := strong.embedding
  obtain_dep ⟨a,C,a',C',s,s',j'⟩ := pred
  have Xtr := v_transitive_l I rank
  let M₁ := smdl_structure_l I (R := C) s.1.2.1
  let N₁ := smdl_structure_l I (R := C') s'.1.2.1
  have ωκ := ed_critical_omega_l I Z hw strong.embedding Xtr strong.transitive strong.critical
  have ωi := strong.critical.fixed ω ωκ
  obtain ⟨Vκ,rκ⟩ := ZF.v_exists_l I Z strong.critical.ordinal
  have lo := ZF.v_mono_l I Z r₀ rκ (strong.critical.ordinal.transitive.memberSubset θκ)
  have fixed := strong.low_fixed_l Z hw rank rδ.isLimitOrdinal rV rL.isLimitOrdinal κL rκ
  have env a (edge : Rd_entry_d a a i) : M.mem a X ∧ M.mem a N :=
    ⟨j'.1.1.input_mem_of_pairMember edge,j'.1.1.output_mem_of_pairMember edge⟩
  have touch := fun a (h : M.mem a V₀) => env a (fixed a (lo a h))
  let w : M₁.Domain := ⟨ω,(env ω ωi).1⟩
  let w' : N₁.Domain := ⟨ω,(env ω ωi).2⟩
  let Q₁ : M₁.Domain := ⟨Q,(touch Q q₀).1⟩
  let T₁ : M₁.Domain := ⟨T,(touch T t₀).1⟩
  let z₁ : M₁.Domain := ⟨z,(touch z z₀).1⟩
  let ρ : Env M₁ 4 := ⟨fun j => [z₁,T₁,Q₁,w].get j,fun _ => w⟩
  let η : Env N₁ 4 := ⟨fun j => [z',T',Q',w'].get j,fun _ => w'⟩
  have tr := smap_source_l I Z hw s.1 s'.1 j' cr_pred_congr_m cr_pred_congr_closed_l ρ η
    (Fin.cases (fixed z (lo z z₀)) (Fin.cases (fixed T (lo T t₀))
      (Fin.cases (fixed Q (lo Q q₀)) (Fin.cases ωi (fun j => Fin.elim0 j)))))
  let M₂ := rt_model_l X ⟨w⟩
  let N₂ := rt_model_l N ⟨w'⟩
  have i₁ : Function.Injective (Subtype.val : M₂.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have f₁ (a : M₂.Domain) y : M.mem y a.val ↔ ∃ v : M₂.Domain, M₂.mem v a ∧ v.val = y := by
    constructor
    · intro h
      exact ⟨⟨y,Xtr a.val a.property y h⟩,h,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact h
  have K : M₂.Models KP := ZF.modelsKP (ZFC.models_zf_l (zX.membership_l I Z hw mX ⟨w⟩))
  have sameN {a b : N₂.Domain} : N₂.mem a b ↔ N₀.mem a b :=
    (smem_member_l I mN.1 mN.2 a b).symm
  have ontoN : Function.Surjective (id : N₀.Domain → N₂.Domain) := fun a => ⟨a,rfl⟩
  have jN : @Pe_d N₀ N₂ id := fun φ _ ρ =>
    @formula_image_l N₀ N₂ id ontoN (fun a b => sameN.symm) _ φ ρ
  have congr := (cr_pred_congr_sat_l Z strong.transitive s' w' Q' T' z').mp (tr.mp
    ((cr_pred_congr_sat_l Z Xtr s w Q₁ T₁ z₁).mpr (by
      intro a b p q hit qp eq na nb
      obtain_dep ⟨_,na₀,force⟩ := (ground a.val p.val a.property p.property).mp hit
      obtain_dep ⟨H,bH,HS⟩ := nb
      have nb₀ : Name_d M Q b.val := ⟨H.val,bH,(image_supp_l K Z.1 Subtype.val i₁ f₁).mp HS⟩
      have eq' := image_eq_force_l K Z.1 Subtype.val i₁ f₁ eq
      have qp' : Below_d M Q T z q.val p.val :=
        ⟨qp.1,fun e => qp.2.1 (Subtype.ext e),
          (image_entry_iff_l Subtype.val i₁ f₁ (KP.exists_pair K) Z.1 q p T₁).mp qp.2.2⟩
      have lower : Mem_force_d M Q T z q.val a.val σ := ⟨qp'.1,fun u hu =>
        force.2 u (below_trans_l O force.1 hu qp')⟩
      exact (ground b.val q.val b.property q.property).mpr ⟨qp'.1,nb₀,
        mem_force_left_l O Z na₀ nb₀ (qval_name_l σA) eq' lower⟩)))
  have GN : Generic_d N₀ Q' T' z' (G ∘ Subtype.val) := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf
  have predValue {s₀ : M.Domain} {x : E.Domain} (bs : Entry_d E (e s₀) x F) :
      E.mem x U ↔ ∃ p, G p ∧ Wd_budget_d B ω s₀ p := by
    constructor
    · intro ux
      obtain_dep ⟨_,t,p,tx,gp,hit⟩ := (uspec x).mp ux
      obtain_dep ⟨a,u,at₀,au,_,ux⟩ := (table t x).mp tx
      obtain_dep ⟨b,v,bs₀,bv,_,vx⟩ := (table s₀ x).mp bs
      obtain_dep ⟨d,gd,ed⟩ := (qval_eq_l ON ZN GN au bv).mpr (ji (ux.trans vx.symm))
      let p' : N₀.Domain := ⟨p,strong.transitive Q Q'.property p (g.proper p gp).1⟩
      have gp' : (G ∘ Subtype.val) p' := gp
      obtain_dep ⟨q,gq,qd,qp⟩ := GN.directed d p' gd gp'
      have qd' : Below_d N₀ Q' T' z' q d := ⟨(GN.proper q gq).1,(GN.proper q gq).2,qd⟩
      have qp' : Below_d N₀ Q' T' z' q p' := ⟨(GN.proper q gq).1,(GN.proper q gq).2,qp⟩
      have aq := eq_force_lower_l ON ZN (qval_name_l au) (qval_name_l bv) d q ed.1 qd' ed
      have n₂ : Extensional N₂ := rt_model_ext_l Z.1 strong.transitive ⟨w'⟩
      have trBelow : Below_d N₂ Q' T' z' q p' := (em_below_l ZN.1 n₂ id jN Q' T' z' q p').mp qp'
      have trEq := (em_eq_force_l ZN.1 n₂ id jN).mp aq
      have trName {t : N₀.Domain} (h : Name_d N₀ Q' t) : Name_d N₂ Q' t :=
      (em_name_l ZN.1 n₂ id jN).mp h
      have bq := congr a b p' q (at₀.symm ▸ hit) trBelow trEq (trName (qval_name_l au)) (trName (qval_name_l bv))
      exact ⟨q.val,gq,bs₀ ▸ bq⟩
    · rintro ⟨p,gp,h⟩
      obtain_dep ⟨_,u,_,_,_,ux⟩ := (table s₀ x).mp bs
      exact (uspec x).mpr ⟨(jY x).mpr ⟨u,ux⟩,s₀,p,bs,gp,h⟩
  have win x (xW : E.mem x W) : E.mem x A ↔ E.mem x U := by
    obtain_dep ⟨s,sV,sx⟩ := names W rW x xW
    exact (read s sV x sx).trans (predValue (into sV sx).2).symm
  refine_pack ⟨L,V,R,N,S,B,i,k,Lδ,κL,νL,rL,sL,rV,strong,W,Y,U,F,rW,Yt,window,high,allord,uspec,win,reads,?_⟩
  let M₀ := smdl_structure_l I (R := R) mX.1.2.1
  let ZM := ZFC.models_zf_l (zX.native_l I Z hw)
  let Q₀ : M₀.Domain := ⟨Q,(touch Q q₀).1⟩
  let T₀ : M₀.Domain := ⟨T,(touch T t₀).1⟩
  let z₀' : M₀.Domain := ⟨z,(touch z z₀).1⟩
  have mi : Function.Injective (Subtype.val : M₀.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have mf := smem_full_l I mX Xtr
  have OM : Cond_order_d M₀ Q₀ T₀ z₀' := image_cond_order_reflect_l (ZF.modelsKP ZM) Z.1 Subtype.val mi mf O
  have GM : Generic_d M₀ Q₀ T₀ z₀' (G ∘ Subtype.val) := g.ground_pull_l (ZF.modelsKP ZM) Z.1 Subtype.val mi mf
  have ωδ := rδ.isCardinal.1.transitive κ κδ ω ωκ
  obtain_dep ⟨X',F',rank',j₀,j₀i,j₀X,j₀f,vals₀,eval₀,table₀⟩ :=
    rank_extension_l CM mX hw ωδ rδ sδ rank ZM OM g gb e ei ef ec
  obtain_dep ⟨h,he,hmap⟩ := map.project_l I Z hw mX.1 mN.1
  have fixedH (t : M₀.Domain) (tV : M.mem t.val Vκ) : (h t).val = t.val :=
    map.1.1.1.2 t.val (h t).val t.val (hmap t) (fixed t.val tV)
  have move (p : M₀.Domain) (hp : (G ∘ Subtype.val) p) : (G ∘ Subtype.val) (h p) := by
    change G (h p).val
    rw [fixedH p (v_transitive_l I rκ Q (lo Q q₀) p.val (g.proper p.val hp).1)]
    exact hp
  obtain_dep ⟨l,li,le,lv,_⟩ := em_lift_same_l ZM ZN h he
    (Subtype.ext (fixedH Q₀ (lo Q q₀))) (Subtype.ext (fixedH T₀ (lo T t₀)))
    (Subtype.ext (fixedH z₀' (lo z z₀))) OM GM GN move
  let E₀ := extension_l M₀ ZM Q₀ T₀ z₀' (G ∘ Subtype.val)
  let E₁ := extension_l N₀ ZN Q' T' z' (G ∘ Subtype.val)
  let ρ : Env E 3 := ⟨fun u => [F',e i,F].get u,fun _ => F⟩
  let φ : BinarySchema 3 := { code := closedₛ set[5] ⟪∃ t s,
    ⌜rd_entry0_m⌝ₚ(t,⌜(.bound 1 : Term 5)⌝ₛ,⌜(.bound 2 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(t,s,⌜(.bound 3 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(s,⌜(.bound 0 : Term 5)⌝ₛ,⌜(.bound 4 : Term 5)⌝ₛ)⟫ }
  have sat x y : φ.denote ρ x y ↔ ∃ t s, Entry_d E t x F' ∧ Entry_d E t s (e i) ∧ Entry_d E s y F := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1]
    rfl
  have compose (a : E₀.Domain) : φ.denote ρ (j₀ a) (j (l a)) := by
    obtain_dep ⟨t,_,ta⟩ := value_name_l a
    have ht := vals₀ t a ta
    have hy := lv t a ta
    exact (sat _ _).mpr ⟨e t.val,e (h t).val,(table₀ _ _).mpr ⟨t.property,ht⟩,
      (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1 _ _ _).mp (hmap t),
      (table _ _).mpr ⟨h t,l a,rfl,hy,vals _ _ hy,rfl⟩⟩
  have unique (a : E₀.Domain) (y : E.Domain) (xy : φ.denote ρ (j₀ a) y) : y = j (l a) := by
    obtain_dep ⟨t,s,ta,ts,sy⟩ := (sat _ _).mp xy
    obtain_dep ⟨t,s,ts',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZE.1 e ei ef ts
    obtain_dep ⟨tX,tx⟩ := (table₀ t _).mp ta
    let b : M₀.Domain := ⟨t,tX⟩
    obtain_dep ⟨d,bd,eq⟩ := eval₀ t tX _ tx
    have da := j₀i eq
    subst d
    have hs : (h b).val = s := map.1.1.1.2 t (h b).val s (hmap b) ts'
    obtain_dep ⟨c,u,cu,cv,_,uy⟩ := (table s y).mp sy
    have hc : c = h b := Subtype.ext (cu.trans hs.symm)
    subst c
    exact uy.symm.trans (congrArg j (qval_unique_l cv (lv b a bd)))
  obtain_dep ⟨J',fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J φ ρ (source := X') (target := Y)
    (fun x hx => by
      obtain ⟨a,rfl⟩ := (j₀X x).mp hx
      exact ⟨j (l a),compose a⟩)
    (fun x hx y z hy hz => by
      obtain ⟨a,rfl⟩ := (j₀X x).mp hx
      exact (unique a y hy).trans (unique a z hz).symm)
    (fun x y hx hxy => by
      obtain ⟨a,rfl⟩ := (j₀X x).mp hx
      exact (unique a y hxy).symm ▸ (jY _).mpr ⟨l a,rfl⟩)
  have edge (a : E₀.Domain) := (graph (j₀ a) (j (l a))).mpr ⟨(j₀X _).mpr ⟨a,rfl⟩,compose a⟩
  have inj : E.IsSetInjectionFromTo J J' X' Y := ⟨fn,fun x x' y xy x'y => by
    obtain ⟨a,rfl⟩ := (j₀X x).mp (fn.input_mem_of_pairMember xy)
    obtain ⟨b,rfl⟩ := (j₀X x').mp (fn.input_mem_of_pairMember x'y)
    exact congrArg j₀ (li (ji ((unique a y ((graph _ _).mp xy).2).symm.trans
      (unique b y ((graph _ _).mp x'y).2))))⟩
  have old {a a' : M.Domain} (ab : Rd_entry_d a a' i) : Entry_d E (e a) (e a') J' := by
    let x : M₀.Domain := ⟨a,map.1.1.input_mem_of_pairMember ab⟩
    have eq : (h x).val = a' := map.1.1.1.2 a (h x).val a' (hmap x) ab
    let p : M₀.Domain := ⟨b,Xtr Q Q₀.property b (g.proper b gb).1⟩
    have pQ : M₀.mem p Q₀ := (image_member_l Subtype.val mi mf).mp (g.proper b gb).1
    obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M₀ ZM pQ x
    obtain_dep ⟨u,tu⟩ := name_value_l (R := T₀) (z := z₀') (U := G ∘ Subtype.val) nt
    have ta := (image_check_l Subtype.val mi mf (ZF.modelsKP ZM) Z.1 ct)
    have hp := fixedH p (v_transitive_l I rκ Q (lo Q q₀) p.val (g.proper b gb).1)
    have tb : Check_d M (h p).val (h x).val (h t).val :=
      image_check_l Subtype.val ni nf (ZF.modelsKP ZN) Z.1 ((em_check_l ZM.1 ZN.1 h he).mp ct)
    rw [hp,eq] at tb
    have ua := qval_unique_l (vals₀ t u tu) (ec a t.val ta)
    have ub := qval_unique_l (vals (h t) (l u) (lv t u tu)) (ec a' (h t).val tb)
    exact ua ▸ ub ▸ edge u
  have crit : Wd_crit_d J X' J' (e κ) (e k) := ⟨ord strong.critical.ordinal,
    (ZF.v_ordinal_mem_l J ZE rank' (image_member_l e ei ef |>.mpr κδ)),ord strong.critical.ordinal_image,
    old strong.critical.image,fun eq => strong.critical.moved (ei eq),fun x hx => by
      obtain ⟨a,aκ,rfl⟩ := (ef κ x).mp hx
      exact old (strong.critical.fixed a aκ)⟩
  refine_pack ⟨X',J',rank',inj,crit,?_,?_⟩
  · intro x y xy
    obtain ⟨a,rfl⟩ := (j₀X x).mp (fn.input_mem_of_pairMember xy)
    have same := unique a y ((graph _ _).mp xy).2
    subst y
    obtain_dep ⟨t,_,tu⟩ := value_name_l a
    have tv := lv t a tu
    have hit := (table _ _).mpr ⟨h t,l a,rfl,tv,vals _ _ tv,rfl⟩
    have σt := vals₀ t a tu
    have compare p (gp : G p) : Mem_force_d M Q T z p t.val σ ↔
        Wd_budget_d B ω (h t).val p := by
      have pV := v_transitive_l I rκ Q (lo Q q₀) p (g.proper p gp).1
      have pX := (env p (fixed p pV)).1
      exact (⟨fun h => ⟨(g.proper p gp).1,qval_name_l σt,h⟩,fun h => h.2.2⟩ : _ ↔ _).trans
        (((ground _ _ t.property pX).symm).trans
          (wd_budget_map_l Z hw Xtr strong.transitive strong.embedding ωi (hmap t) (fixed p pV)))
    exact (qval_mem_forcing_l O Z g σt σA).symm.trans <|
      (exists_congr fun p => and_congr_right fun gp => compare p gp).trans (predValue hit).symm
  · let ZM₂ := ZFC.models_zf_l (zX.membership_l I Z hw mX ⟨w⟩)
    let ZN₂ := ZFC.models_zf_l (zN.membership_l I Z hw mN ⟨w'⟩)
    have m₂ : @Pe_d M₂ M₀ id := fun φ _ ρ =>
      @formula_image_l M₂ M₀ id (fun a => ⟨a,rfl⟩)
        (fun a b => (smem_member_l I mX.1 mX.2 a b).symm) _ φ ρ
    have n₂ : @Pe_d N₂ N₀ id := fun φ hc ρ =>
      (jN φ hc (⟨ρ.bound,ρ.free⟩ : Env N₀ _)).symm
    have OM₂ : Cond_order_d M₂ Q₀ T₀ z₀' := @em_order_l M₀ M₂ ZM.1 ZM₂.1 id
      (fun φ hc ρ => (m₂ φ hc (⟨ρ.bound,ρ.free⟩ : Env M₂ _)).symm) _ _ _ OM
    have ON₂ : Cond_order_d N₂ Q' T' z' := @em_order_l N₀ N₂ ZN.1 ZN₂.1 id jN _ _ _ ON
    have GM₂ : Generic_d M₂ Q₀ T₀ z₀' (G ∘ Subtype.val) :=
      g.ground_pull_l (ZF.modelsKP ZM₂) Z.1 Subtype.val i₁ f₁
    have f₂ (a : N₂.Domain) y : M.mem y a.val ↔ ∃ v : N₂.Domain, N₂.mem v a ∧ v.val = y := by
      constructor
      · intro h
        exact ⟨⟨y,strong.transitive a.val a.property y h⟩,h,rfl⟩
      · rintro ⟨v,h,rfl⟩
        exact h
    have GN₂ : Generic_d N₂ Q' T' z' (G ∘ Subtype.val) :=
      g.ground_pull_l (ZF.modelsKP ZN₂) Z.1 Subtype.val ni f₂
    obtain_dep ⟨u,ui,ue,uv,us⟩ := @em_lift_same_l M₂ M₀ ZM₂ ZM id m₂ Q₀ T₀ z₀' Q₀ T₀ z₀'
      rfl rfl rfl OM₂ _ _ GM₂ GM (fun _ h => h)
    obtain_dep ⟨v,vi,ve,vv,vs⟩ := @em_lift_same_l N₂ N₀ ZN₂ ZN id n₂ Q' T' z' Q' T' z'
      rfl rfl rfl ON₂ _ _ GN₂ GN (fun _ h => h)
    have hpure : @Pe_d M₂ N₂ h := fun φ hc ρ =>
      (m₂ φ hc ρ).trans ((he φ hc (⟨ρ.bound,ρ.free⟩ : Env M₀ _)).trans
        (jN φ hc (image_env_l h (⟨ρ.bound,ρ.free⟩ : Env M₀ _))))
    obtain_dep ⟨l₂,_,le₂,lv₂,_⟩ := @em_lift_same_l M₂ N₂ ZM₂ ZN₂ h hpure Q₀ T₀ z₀' Q' T' z'
      (Subtype.ext (fixedH Q₀ (lo Q q₀))) (Subtype.ext (fixedH T₀ (lo T t₀)))
      (Subtype.ext (fixedH z₀' (lo z z₀))) OM₂ _ _ GM₂ GN₂ move
    let L₀ := extension_l M₂ ZM₂ Q₀ T₀ z₀' (G ∘ Subtype.val)
    let L₁ := extension_l N₂ ZN₂ Q' T' z' (G ∘ Subtype.val)
    have commute (x : L₀.Domain) : l (u x) = v (l₂ x) := by
      obtain_dep ⟨t,_,tx⟩ := value_name_l x
      exact qval_unique_l (lv t (u x) (uv t x tx)) (vv (h t) (l₂ x) (lv₂ t x tx))
    let P₀ : L₀.Domain → Prop := fun a => E.mem (j₀ (u a)) A
    let P₁ : L₁.Domain → Prop := fun a => E.mem (j (v a)) U
    have down₀ (t : M₂.Domain) (_nt : Name_d M₂ Q₀ t) : Lower_d M Q T z (Wd_budget_d D ω t.val) := by
      intro p q hp hq ht
      have force := (ground t.val p t.property (Xtr Q Q₀.property p hp)).mp ht
      exact (ground t.val q t.property (Xtr Q Q₀.property q hq.1)).mpr
        ⟨hq.1,force.2.1,hq.1,fun r hr => force.2.2.2 r (below_trans_l O hp hr hq)⟩
    have down₁ (t : N₂.Domain) (nt : Name_d N₂ Q' t) : Lower_d M Q T z (Wd_budget_d B ω t.val) := by
      intro p q hp hq b
      let p' : N₂.Domain := ⟨p,strong.transitive Q Q'.property p hp⟩
      let q' : N₂.Domain := ⟨q,strong.transitive Q Q'.property q hq.1⟩
      have low := (pf_local_below_l Z s' (Q := Q') (T := T') (z := z') strong.transitive (ZF.modelsKP ZN₂) p' q').mpr hq
      exact congr t t p' q' b low (eq_force_refl_l ON₂ ZN₂ low.1 nt) nt nt
    have read₀ (t : M₂.Domain) (x : L₀.Domain) (tx : Qval_d M₂ Q₀ T₀ z₀' (G ∘ Subtype.val) t x) :
        (∃ p, G p ∧ Wd_budget_d D ω t.val p) ↔ P₀ x := by
      have val := vals₀ t (u x) (uv t x tx)
      refine (exists_congr fun p => and_congr_right fun gp => ?_).trans (qval_mem_forcing_l O Z g val σA)
      have pQ := (g.proper p gp).1
      exact (ground t.val p t.property (Xtr Q Q₀.property p pQ)).trans
        ⟨fun h => h.2.2,fun h => ⟨pQ,qval_name_l val,h⟩⟩
    have read₁ (t : N₂.Domain) (x : L₁.Domain) (tx : Qval_d N₂ Q' T' z' (G ∘ Subtype.val) t x) :
        (∃ p, G p ∧ Wd_budget_d B ω t.val p) ↔ P₁ x := by
      have tv := vv t x tx
      exact (predValue ((table _ _).mpr ⟨t,v x,rfl,tv,vals _ _ tv,rfl⟩)).symm
    let L₀' := pf_expand_l L₀ P₀
    let L₁' := pf_expand_l L₁ P₁
    have enriched {n} (φ : Pf_formula n) (fc : φ.FreeClosed) (η : Env L₀' n) :
        Pf_sat_d η φ ↔ Pf_sat_d (@image_env_l L₀' L₁' l₂ n η) φ := by
      obtain ⟨ρ,hr⟩ := lift_env_l ZM₂ (⟨η.bound,η.free⟩ : Env L₀ n)
      let ρ₀ : Env M₁ n := ⟨ρ.bound,ρ.free⟩
      let ρ₁ : Env N₁ n := ⟨fun a => h (ρ.bound a),fun a => h (ρ.free a)⟩
      let η₁ := @image_env_l L₀' L₁' l₂ n η
      have hr' : Env_val_d ZN₂ (⟨ρ₁.bound,ρ₁.free⟩ : Env N₂ n) (⟨η₁.bound,η₁.free⟩ : Env L₁ n) := by
        intro t
        cases t with
        | free a => exact lv₂ _ _ (hr (.free a))
        | bound a => exact lv₂ _ _ (hr (.bound a))
      have v₀ := (pf_formula_eval_l Z s (ω := w) (Q := Q₁) (T := T₁) (z := z₁)
        Xtr ZM₂ O OM₂ g GM₂ P₀ down₀ read₀ φ fc ρ₀ η hr).2
      have v₁ := (pf_formula_eval_l Z s' (ω := w') (Q := Q') (T := T') (z := z')
        strong.transitive ZN₂ O ON₂ g GN₂ P₁ down₁ read₁ φ fc ρ₁ η₁ hr').2
      refine v₀.symm.trans ((exists_congr fun p => and_congr_right fun gp => ?_).trans v₁)
      have pV := v_transitive_l I rκ Q (lo Q q₀) p (g.proper p gp).1
      have pi := fixed p pV
      let p₀ : M₁.Domain := ⟨p,(env p pi).1⟩
      let p₁ : N₁.Domain := ⟨p,(env p pi).2⟩
      let χ := pf_force_m φ
      have cf := pf_force_closed_l φ fc
      have step := smap_source_l I Z hw s.1 s'.1 j' χ cf
        (pf_env_l ρ₀ w Q₁ T₁ z₁ p₀) (pf_env_l ρ₁ w' Q' T' z' p₁)
        (Fin.cases pi (Fin.cases (fixed z (lo z z₀)) (Fin.cases (fixed T (lo T t₀))
          (Fin.cases (fixed Q (lo Q q₀)) (Fin.cases ωi (fun j => hmap (ρ.bound j)))))))
      exact (pf_read_l Z s w Q₁ T₁ z₁ p₀ cf ρ₀).trans (step.trans (pf_read_l Z s' w' Q' T' z' p₁ cf ρ₁).symm)
    intro nx ny
    let E₂ := rt_model_l X' nx
    let E₃ := rt_model_l Y ny
    let b : L₀.Domain → E₂.Domain := fun a => ⟨j₀ (u a),(j₀X _).mpr ⟨u a,rfl⟩⟩
    let c : L₁.Domain → E₃.Domain := fun a => ⟨j (v a),(jY _).mpr ⟨v a,rfl⟩⟩
    have bo : Function.Surjective b := by
      intro a
      obtain_dep ⟨t,eq⟩ := (j₀X a.val).mp a.property
      obtain ⟨s,rfl⟩ := us (fun a => ⟨a,rfl⟩) t
      exact ⟨s,Subtype.ext eq⟩
    have co : Function.Surjective c := by
      intro a
      obtain_dep ⟨t,eq⟩ := (jY a.val).mp a.property
      obtain ⟨s,rfl⟩ := vs (fun a => ⟨a,rfl⟩) t
      exact ⟨s,Subtype.ext eq⟩
    have member₀ (x y : L₀.Domain) : L₀.mem x y ↔ E₀.mem (u x) (u y) :=
      @em_member_l L₀ E₀ u ue x y
    have member₁ (x y : L₁.Domain) : L₁.mem x y ↔ E₁.mem (v x) (v y) :=
      @em_member_l L₁ E₁ v ve x y
    have bm (x y : L₀.Domain) : L₀.mem x y ↔ E₂.mem (b x) (b y) := by
      refine (member₀ x y).trans ⟨fun h => (j₀f (u y) (j₀ (u x))).mpr ⟨u x,h,rfl⟩,?_⟩
      intro h
      obtain_dep ⟨t,ty,eq⟩ := (j₀f (u y) (j₀ (u x))).mp h
      have e : t = u x := j₀i eq
      exact e ▸ ty
    have cm (x y : L₁.Domain) : L₁.mem x y ↔ E₃.mem (c x) (c y) := by
      refine (member₁ x y).trans ⟨fun h => (jf (v y) (j (v x))).mpr ⟨v x,h,rfl⟩,?_⟩
      intro h
      obtain_dep ⟨t,ty,eq⟩ := (jf (v y) (j (v x))).mp h
      have e : t = v x := ji eq
      exact e ▸ ty
    have bi : Function.Injective b := fun x y eq => ui (j₀i (congrArg Subtype.val eq))
    have ci : Function.Injective c := fun x y eq => vi (ji (congrArg Subtype.val eq))
    obtain_dep ⟨back,backEq⟩ := Classical.axiomOfChoice bo
    have graph₀ (a : L₀.Domain) : Entry_d E (b a).val (c (l₂ a)).val J' := by
      change Entry_d E (j₀ (u a)) (j (v (l₂ a))) J'
      exact commute a ▸ edge (u a)
    refine ⟨c ∘ l₂ ∘ back,?_,fun a => congrArg Subtype.val (backEq a) ▸ graph₀ (back a),?_⟩
    · intro n φ hc η
      let η₀ := image_env_l back η
      have base : @image_env_l L₀ E₂ b n η₀ = η := by
        exact congrArg (fun f => (⟨fun i => f (η.bound i),fun i => f (η.free i)⟩ : Env E₂ n)) (funext backEq)
      exact (base ▸ (@formula_image_l L₀ E₂ b bo bm n φ η₀).symm).trans
        ((le₂ φ hc η₀).trans (@formula_image_l L₁ E₃ c co cm n φ (image_env_l l₂ η₀)))
    · intro n φ hc η
      let E₂' := pf_expand_l E₂ (fun a => E.mem a.val A)
      let E₃' := pf_expand_l E₃ (fun a => E.mem a.val U)
      let η₀ := @image_env_l E₂' L₀' back n η
      have base : @image_env_l L₀' E₂' b n η₀ = η := by
        exact congrArg (fun f => (⟨fun i => f (η.bound i),fun i => f (η.free i)⟩ : Env E₂' n)) (funext backEq)
      have low x y : L₀'.mem x y ↔ E₂'.mem (b x) (b y) :=
        or_congr (bm x y) (and_congr_left fun _ => ⟨congrArg b,fun h => bi h⟩)
      have high x y : L₁'.mem x y ↔ E₃'.mem (c x) (c y) :=
        or_congr (cm x y) (and_congr_left fun _ => ⟨congrArg c,fun h => ci h⟩)
      exact (base ▸ (@pf_sat_image_l L₀' E₂' b bi bo low n φ η₀).symm).trans
        ((enriched φ hc η₀).trans (@pf_sat_image_l L₁' E₃' c ci co high n φ (@image_env_l L₀' L₁' l₂ n η₀)))

end YesMetaZFC.SetTheory.Stationary
