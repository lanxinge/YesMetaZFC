import YesMetaZFC.Model.Forcing.Boolean.NameHomData
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.SetTheory.ProjectReflection

section _merged_0_NameHomSyntax
/-! # 名字诱导图的有限参数反射公式 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

set_predicate Nh_formula_d / nh_m (B R z b p Q T w 𝒟 τ K S e C L V d F) in M using I, hZF, hZF.1 satisfies nh_formula_l :=
  ⟪cond_order_sat_l(B, R, z) ∧ cond_order_sat_l(Q, T, w) ∧ b ∈ B ∧ p ∈ B ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(p, z)) ∧ entry_sat_l(p, b, R) ∧
    Formula.satisfies_isPowerSet_iff(𝒟, Q) ∧ gn_sat_l(B, R, z, b, Q, T, w, 𝒟, τ, p) ∧ (∀ U, U ∈ K ↔
    ropen_sat_l(Q, T, w, U)) ∧ (∀ q, ¬ q ∈ e) ∧ (∀ U, ∀ W, entry_sat_l(U, W, S) ↔ (U ∈ K ∧ W ∈ K ∧ U ⊆ W)) ∧
    BooleanZF.cba_sat_l(K, S, e) ∧ ropen_sat_l(B, R, z, C) ∧ p ∈ C ∧ (∀ U, ropen_sat_l(B, R, z, U) → p ∈ U →
    C ⊆ U) ∧ (∀ X, X ∈ L ↔ (ropen_sat_l(B, R, z, X) ∧ X ⊆ C)) ∧ (∀ q, ¬ q ∈ d) ∧
    (∀ X ∈ L, ∀ Y ∈ L, entry_sat_l(X, Y, V) ↔ X ⊆ Y) ∧ BooleanZF.cba_sat_l(L, V, d) ∧
    Formula.satisfies_isFunctionFromTo_iff(F, K, L) ∧ (∀ U, ∀ X, entry_sat_l(U, X, F) →
    ∃ W, bv_hit_sat_l(B, R, z, b, τ, U, W) ∧ (∀ q, q ∈ X ↔ (q ∈ W ∧ q ∈ C)))⟫

theorem nh_sat_l {n} (ρ : Env M n) (B R z b p Q T w 𝒟 τ K S e C L V d F : Term n) :
    Formula.satisfies ρ (nh_m B R z b p Q T w 𝒟 τ K S e C L V d F) ↔
      Nh_d hZF (B.eval ρ) (R.eval ρ) (z.eval ρ) (b.eval ρ) (p.eval ρ) (Q.eval ρ) (T.eval ρ) (w.eval ρ)
        (𝒟.eval ρ) (τ.eval ρ) (K.eval ρ) (S.eval ρ) (e.eval ρ) (C.eval ρ) (L.eval ρ) (V.eval ρ) (d.eval ρ) (F.eval ρ) := by
  simp only [nh_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,cond_order_sat_l hZF.1,
    Formula.satisfies_isPowerSet_iff,gn_sat_l hZF.1,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_subset_iff,entry_sat_l M hZF.1,ropen_sat_l hZF,BooleanZF.cba_sat_l I hZF.1,
    Formula.satisfies_isFunctionFromTo_iff I hZF.1,bv_hit_sat_l hZF,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨big,small,base,hp,hz,pb,power,name,family,empty,order,source,cone,point,minimal,
      localFamily,localEmpty,localOrder,target,fn,graph⟩
    exact_pack ⟨big,small,base,⟨hp,hz⟩,pb,power,name,family,empty,order,source,cone,point,minimal,
      localFamily,localEmpty,(fun X Y hx hy => localOrder X hx Y hy),target,fn,graph⟩
  · intro h
    exact_pack ⟨h.big,h.small,h.base,h.positive.1,h.positive.2,h.below,h.power,h.name,h.family,h.empty,h.order,
      h.source,h.cone,h.point,h.minimal,h.localFamily,h.localEmpty,
      (fun X hx Y hy => h.localOrder X Y hx hy),h.target,h.function,h.graph⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_NameHomSyntax

section _merged_1_NameHomCountable
/-! # 可数反射模型中的命中图完全性

可数性只用于在反例条件下构造泛型；主定理随后用原公式反射消去它。
任意内部上确界的保持直接消费小泛型对原模型稠密集的命中性质。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {B R z b p Q T w 𝒟 τ K S e C L V d F : M.Domain}

theorem Nh_d.read_l (h : Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F)
    {G : M.Domain → Prop} (generic : Generic_d M B R z G) (hp : G p) :
    ∃ H : M.Domain → Prop, Generic_d M Q T w H ∧
      (∀ q, H q ↔ ∃ a, Check_d M b q a ∧ ∃ r, G r ∧ Mem_force_d M B R z r a τ) ∧
      ∀ U X, Entry_d M U X F → ((∃ q, G q ∧ M.mem q X) ↔ ∃ q, H q ∧ M.mem q U) := by
  have hb := generic.upward p b hp h.base h.below
  obtain_dep ⟨Y,value⟩ := name_value_l (R := R) (z := z) (U := G) h.name.1
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l h.big hZF generic hb
  have small := h.name.value_l hZF h.big h.power generic hp value j inj full checks
  refine ⟨_,small,?_,fun U X ux => ?_⟩
  · intro q
    constructor
    · intro hq
      obtain_dep ⟨a,check,_,_⟩ := zf_check_l M hZF h.base q
      exact ⟨a,check,(qval_mem_forcing_l h.big hZF generic (checks q a check) value).mpr hq⟩
    · rintro ⟨a,check,hit⟩
      exact (qval_mem_forcing_l h.big hZF generic (checks q a check) value).mp hit
  · obtain_dep ⟨W,truth,inter⟩ := h.graph U X ux
    have hits := ropen_hit_inter_l (truth.regular_l hZF h.big h.base h.name.1) h.cone inter generic
    apply hits.trans ((and_iff_left ⟨p,hp,h.point⟩).trans ?_)
    exact (truth.value_l hZF h.big generic hb value j full checks).trans
      (exists_congr fun q => and_comm)

theorem Nh_d.meet_values_l (h : Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F)
    {X Y Z : M.Domain} (hx : M.mem X L) (hy : M.mem Y L) (meet : BooleanZF.Meet_d I L V X Y Z) :
    ∀ q, M.mem q Z ↔ M.mem q X ∧ M.mem q Y := by
  obtain_dep ⟨W,regular,values⟩ := ropen_inter_l hZF ((h.localFamily X).mp hx).1 ((h.localFamily Y).mp hy).1
  have hw := (h.localFamily W).mpr ⟨regular,fun q hq => ((h.localFamily X).mp hx).2 q ((values q).mp hq).1⟩
  have wz := (meet.2 W hw).mpr ⟨(h.localOrder W X hw hx).mpr (fun q hq => ((values q).mp hq).1),
    (h.localOrder W Y hw hy).mpr (fun q hq => ((values q).mp hq).2)⟩
  have bounds := BooleanZF.meet_bounds_d I h.target.order meet
  exact fun q => ⟨fun hq => ⟨(h.localOrder Z X meet.1 hx).mp bounds.1 q hq,
    (h.localOrder Z Y meet.1 hy).mp bounds.2 q hq⟩,
    fun hq => (h.localOrder W Z hw meet.1).mp wz q ((values q).mpr hq)⟩

theorem Nh_d.test_l (h : Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F)
    (f : Nat → M.Domain) (onto : Function.Surjective f) {X Y : M.Domain} (hx : M.mem X L) (hy : M.mem Y L) :
    Entry_d M X Y V ↔ ∀ G, Generic_d M B R z G → G p →
      (∃ q, G q ∧ M.mem q X) → ∃ q, G q ∧ M.mem q Y := by
  apply (h.localOrder X Y hx hy).trans
  refine ⟨fun sub G _ _ ⟨q,hq,qx⟩ => ⟨q,hq,sub q qx⟩,fun test => ?_⟩
  exact ropen_countable_le_l hZF h.big f onto h.positive.1 h.positive.2 h.point h.minimal
    ((h.localFamily X).mp hx).1 ((h.localFamily Y).mp hy).1 ((h.localFamily X).mp hx).2 test

theorem Nh_d.countable_complete_l (h : Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F)
    (f : Nat → M.Domain) (onto : Function.Surjective f) : BooleanZF.Cbh_d I K S e L V d F := by
  have out {U X} (ux : Entry_d M U X F) := h.function.output_mem_of_pairMember ux
  have inp {U X} (ux : Entry_d M U X F) := h.function.input_mem_of_pairMember ux
  have test {X Y} (hx : M.mem X L) (hy : M.mem Y L) := h.test_l hZF f onto hx hy
  have hitMeet {X Y Z} (hx : M.mem X L) (hy : M.mem Y L) (meet : BooleanZF.Meet_d I L V X Y Z)
      {G : M.Domain → Prop} (generic : Generic_d M B R z G) :=
    ropen_hit_inter_l ((h.localFamily X).mp hx).1 ((h.localFamily Y).mp hy).1
      (h.meet_values_l hZF hx hy meet) generic
  refine ⟨⟨h.function,?_,?_,?_⟩,?_⟩
  · obtain_dep ⟨X,hx,ex⟩ := h.function.2.2 e h.source.bot_mem
    have xd := (test hx h.target.bot_mem).mpr (by
      intro G generic hp hit
      obtain_dep ⟨H,_,_,read⟩ := h.read_l hZF generic hp
      obtain_dep ⟨q,_,qe⟩ := (read e X ex).mp hit
      exact (h.empty q qe).elim)
    have eq := h.target.order.antisymm X d hx h.target.bot_mem xd (h.target.bot_le X hx)
    exact eq ▸ ex
  · intro A A₂ D X Y Z ax ay dz meet
    have semantic G (generic : Generic_d M B R z G) (hp : G p) :
        (∃ q, G q ∧ M.mem q Z) ↔ (∃ q, G q ∧ M.mem q X) ∧ ∃ q, G q ∧ M.mem q Y := by
      obtain_dep ⟨H,small,_,read⟩ := h.read_l hZF generic hp
      have inter := ropen_meet_values_l hZF h.family h.order h.source.toBoolean_d (inp ax) (inp ay) meet
      exact (read D Z dz).trans ((ropen_hit_inter_l ((h.family A).mp (inp ax))
        ((h.family A₂).mp (inp ay)) inter small).trans (and_congr (read A X ax).symm (read A₂ Y ay).symm))
    refine ⟨out dz,fun W hw => ⟨fun wz => ⟨?_,?_⟩,?_⟩⟩
    · exact (test hw (out ax)).mpr (fun G generic hp hit =>
        ((semantic G generic hp).mp ((test hw (out dz)).mp wz G generic hp hit)).1)
    · exact (test hw (out ay)).mpr (fun G generic hp hit =>
        ((semantic G generic hp).mp ((test hw (out dz)).mp wz G generic hp hit)).2)
    · rintro ⟨wx,wy⟩
      exact (test hw (out dz)).mpr (fun G generic hp hit => (semantic G generic hp).mpr
        ⟨(test hw (out ax)).mp wx G generic hp hit,(test hw (out ay)).mp wy G generic hp hit⟩)
  · intro A N X Y ax ny neg
    have semantic G (generic : Generic_d M B R z G) (hp : G p) :
        (∃ q, G q ∧ M.mem q Y) ↔ ¬ ∃ q, G q ∧ M.mem q X := by
      obtain_dep ⟨H,small,_,read⟩ := h.read_l hZF generic hp
      exact (read N Y ny).trans ((ropen_hit_neg_l hZF h.small h.family h.order small h.source.toBoolean_d h.empty (inp ax) neg).trans
        (not_congr (read A X ax).symm))
    refine ⟨out ny,fun W hw => ⟨?_,?_⟩⟩
    · intro wy Z meet
      apply (test meet.1 h.target.bot_mem).mpr
      intro G generic hp hit
      obtain_dep ⟨hitW,hitX⟩ := (hitMeet hw (out ax) meet generic).mp hit
      exact ((semantic G generic hp).mp ((test hw (out ny)).mp wy G generic hp hitW) hitX).elim
    · intro all
      obtain_dep ⟨Z,meet⟩ := h.target.meet W X hw (out ax)
      apply (test hw (out ny)).mpr
      intro G generic hp hitW
      apply (semantic G generic hp).mpr
      intro hitX
      obtain_dep ⟨q,_,qd⟩ := (test meet.1 h.target.bot_mem).mp (all Z meet) G generic hp
        ((hitMeet hw (out ax) meet generic).mpr ⟨hitW,hitX⟩)
      exact h.localEmpty q qd
  · intro D A X sub sup ax
    constructor
    · intro U Y hu uy
      apply (test (out uy) (out ax)).mpr
      intro G generic hp hitY
      obtain_dep ⟨H,_,_,read⟩ := h.read_l hZF generic hp
      obtain_dep ⟨q,hq,qu⟩ := (read U Y uy).mp hitY
      exact (read A X ax).mpr ⟨q,hq,((h.order U A).mp (sup.2.1 U hu)).2.2 q qu⟩
    · intro Z hz upper
      apply (test (out ax) hz).mpr
      intro G generic hp hitX
      obtain_dep ⟨H,small,_,read⟩ := h.read_l hZF generic hp
      obtain_dep ⟨U,hu,hitU⟩ := (ropen_hit_sup_l hZF h.small h.family h.order small h.source.order sub sup).mp ((read A X ax).mp hitX)
      obtain_dep ⟨Y,hy,uy⟩ := h.function.2.2 U (sub U hu)
      exact (test hy hz).mp (upper U Y hu uy) G generic hp ((read U Y uy).mpr hitU)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_NameHomCountable

section _merged_2_NameComplete
/-! # 原小泛型名字诱导的完全同态及主核约化

先把实际图与所有参数一同反射到可数初等模型，完成原公式后再反射回来。
公开定理仅要求原 ZF，不要求地模型外部可数、良基或具备额外泛型。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem Nh_d.complete_l {B R z b p Q T w 𝒟 τ K S e C L V d F : M.Domain}
    (h : Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F) : BooleanZF.Cbh_d I K S e L V d F := by
  let α : Formula 1 18 := nh_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)
  let β : Formula 1 18 := BooleanZF.cbh_m kpair_convention_l
    (.bound 10) (.bound 11) (.bound 12) (.bound 14) (.bound 15) (.bound 16) (.bound 17)
  have hα : α.FreeClosed := by unfold α; apply nh_m_freeClosed <;> rfl
  have hβ : β.FreeClosed := by unfold β; apply BooleanZF.cbh_m_freeClosed <;> rfl
  let ρ : Env M 18 := ⟨fun i => [B,R,z,b,p,Q,T,w,𝒟,τ,K,S,e,C,L,V,d,F].get i,fun _ => B⟩
  have raw : Formula.satisfies ρ α := (nh_sat_l hZF ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr h
  have result := FirstOrderSemantics.countable_consequence_l (Γ := ZF) α β hα hβ (fun N hN f onto η raw => by
    have data := (nh_sat_l hN η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp raw
    exact (BooleanZF.cbh_sat_l (kpair_interpretation_l N hN.1 (KP.exists_pair (ZF.modelsKP hN)))
      hN.1 η _ _ _ _ _ _ _).mpr (data.countable_complete_l hN f onto)) hZF ρ raw
  exact (BooleanZF.cbh_sat_l I hZF.1 ρ _ _ _ _ _ _ _).mp result

/-- 从原名字的实际小泛型值出发，自动取得局部条件和完全同态；旧幂集在内部构造。 -/
theorem gn_value_complete_l {B R z b Q T w τ : M.Domain} (O : Cond_order_d M B R z)
    (smallOrder : Cond_order_d M Q T w) {G : M.Domain → Prop} (generic : Generic_d M B R z G) (hb : G b)
    {Y : (extension_l M hZF B R z G).Domain} (value : Qval_d M B R z G τ Y)
    (j : M.Domain → (extension_l M hZF B R z G).Domain) (inj : Function.Injective j)
    (full : ∀ a y, (extension_l M hZF B R z G).mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a))
    (small : Generic_d M Q T w (fun q => (extension_l M hZF B R z G).mem (j q) Y))
    (bound : ∀ y, (extension_l M hZF B R z G).mem y Y → (extension_l M hZF B R z G).mem y (j Q)) :
    ∃ p 𝒟 K S e C L V d F, G p ∧ Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F ∧
      BooleanZF.Cbh_d I K S e L V d F := by
  obtain ⟨𝒟,power⟩ := ZF.exists_powerSet hZF Q
  obtain_dep ⟨p,hp,pb,name⟩ := gn_of_value_l hZF (𝒟 := 𝒟) O generic hb value j inj full checks small bound
  obtain_dep ⟨K,S,e,C,L,V,d,F,data⟩ := nh_exists_l hZF O smallOrder (generic.proper b hb).1
    (generic.proper p hp).1 (generic.proper p hp).2 pb power name
  exact_pack ⟨p,𝒟,K,S,e,C,L,V,d,F,hp,data,data.complete_l hZF⟩

theorem gn_complete_kernel_l {B R z b p Q T w 𝒟 τ : M.Domain} (O : Cond_order_d M B R z)
    (small : Cond_order_d M Q T w) (hb : M.mem b B) (hp : M.mem p B) (hz : p ≠ z)
    (pb : Entry_d M p b R) (power : M.IsPowerSetOf 𝒟 Q) (name : Gn_d B R z b Q T w 𝒟 τ p) :
    ∃ K S e C L V d F N k u A J,
      Nh_d hZF B R z b p Q T w 𝒟 τ K S e C L V d F ∧ BooleanZF.Cbh_d I K S e L V d F ∧
      (∀ a, M.mem a N ↔ M.mem a K ∧ Entry_d M a d F) ∧ BooleanZF.Bsup_d I K S N k ∧
      Entry_d M k d F ∧ BooleanZF.Imp_d I K S k e u ∧ BooleanZF.Bi_d I K S u A ∧
      M.IsRestrictionOf I J F A ∧ BooleanZF.Cba_d I A S e ∧ BooleanZF.Cbh_d I A S e L V d J ∧
      M.IsSetInjectionFromTo I J A L ∧
      (∀ a, M.mem a K → (Entry_d M a d F ↔ Entry_d M a k S)) ∧
      (∀ a b x y, Entry_d M a x J → Entry_d M b y J → (Entry_d M x y V ↔ Entry_d M a b S)) ∧
      ∀ a y, Entry_d M a y F → ∃ c, Entry_d M c y J := by
  obtain_dep ⟨K,S,e,C,L,V,d,F,data⟩ := nh_exists_l hZF O small hb hp hz pb power name
  have complete := data.complete_l hZF
  obtain_dep ⟨N,k,u,A,J,kernel,sup,zero,neg,carrier,cut,algebra,reduced,inj,principal,reflects,range⟩ :=
    complete.kernel_l I hZF data.source data.target.toBoolean_d
  exact_pack ⟨K,S,e,C,L,V,d,F,N,k,u,A,J,data,complete,kernel,sup,zero,neg,⟨neg.1,carrier⟩,
    cut,algebra,reduced,inj,principal,reflects,range⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_NameComplete
