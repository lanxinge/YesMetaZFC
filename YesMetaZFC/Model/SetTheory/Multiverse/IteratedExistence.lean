import YesMetaZFC.Model.SetTheory.Multiverse.ObserverTheory
import YesMetaZFC.Model.SetTheory.Multiverse.ClassDefinition

/-! # Gitman–Hamkins 复复宇宙模型存在定理

观察者内部的复宇宙经隶属同构读出，正好是与观察者拥有同一标准系统的
可数可计算饱和 ZFC 世界。这个族包含观察者自身。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics Model.SmallGraph Surface GhTruth
open Logic FirstOrder
universe u

private theorem mv_read_fun_l {B : Mv_bg_m.{u}} (N M : B.world_m)
    {J : kpair_convention_l.Interpretation N.native_l} (K : Mv_code_m J)
    (h : N.reads_d J K M) :
    ∃ e : K.native_l.Domain → M.native_l.Domain, Function.Injective e ∧ Function.Surjective e ∧
      ∀ a b, K.native_l.mem a b ↔ M.native_l.mem (e a) (e b) := by
  obtain_dep ⟨X,f,hX,b,r⟩ := h
  have row (a : K.native_l.Domain) : ∃ x : M.native_l.Domain, B.model.PairMember B.pair_l a.val.val x.val f := by
    obtain_dep ⟨x,hx,k⟩ := b.1.1.2.2 a.val.val ((hX _).mpr ⟨a.val,rfl,a.property⟩)
    exact ⟨⟨x,hx⟩,k⟩
  obtain ⟨e,he⟩ := Classical.axiomOfChoice row
  refine ⟨e,fun a b' eq => Subtype.ext (Subtype.ext (b.1.2 _ _ _ (eq ▸ he a) (he b'))),?_,
    fun a b => r a.val b.val (e a).val (e b).val (he a) (he b)⟩
  intro x
  obtain_dep ⟨a,ha,k⟩ := b.2 x.val x.property
  obtain ⟨t,rfl,ht⟩ := (hX a).mp ha
  exact ⟨⟨t,ht⟩,Subtype.ext (b.1.1.1.2 _ _ _ (he ⟨t,ht⟩) k)⟩

theorem mm_sg_observed_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w) :
    ∃ (N : (gh_sg_m hw).world_m) (z : N.zfc_d w), Gh_family_d (gh_sg_m hw) N.code ∧
      Mm_observes_d (gh_sg_m hw) (Gh_fixed_d (gh_sg_m hw) N) N z := by
  let B := gh_sg_m hw
  obtain ⟨p,hp⟩ := gh_sg_family_parameter_l hw
  let v : Fin 2 → B.model.Domain := sp_cons p (sp_cons w Fin.elim0)
  obtain_dep ⟨N,hN,b,point⟩ := gh_sg_pointed_observer_l hw v
  have c := gh_sg_observer_certificate_l hw p hp hN
  obtain_dep ⟨z,sat,count⟩ := gh_family_code_l N hN
  have NZ := B.models_l z
  let q := b 0
  let w' := b 1
  have row : sp_cons q (sp_cons w' Fin.elim0) = b :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have pnt : Gh_points_d sg_structure N.native_l v (sp_cons q (sp_cons w' Fin.elim0)) :=
    Eq.mpr (congrArg (Gh_points_d sg_structure N.native_l v) row) point
  let ρ : SetTheory.Env B.model 2 := ⟨v,fun _ => p⟩
  let τ : SetTheory.Env N.native_l 2 := ⟨b,fun _ => q⟩
  have hw' : N.native_l.IsOmega w' :=
    (Formula.satisfies_isOmega_iff τ (.bound 1)).mp
      ((point (Formula.isOmega (.bound 1)) (Formula.isOmega_freeClosed _ rfl) ρ.free τ.free).mp
        ((Formula.satisfies_isOmega_iff ρ (.bound 1)).mpr hw))
  let V := B.inside_l N z w' hw'
  -- 带参数初等性传递完整的一阶证书，定义类的读法则由 N 自己的满足关系给出。
  have cp : Mv_observer_formula_d V.pair_l V.omega q :=
    (mv_observer_sat_l V.pair_l V.zf.1 τ (.bound 1) .newest).mp
      ((point (mv_observer_m (.bound 1) .newest) (mv_observer_m_freeClosed _ _ rfl rfl) ρ.free τ.free).mp
        ((mv_observer_sat_l B.pair_l B.zf.1 ρ (.bound 1) .newest).mpr c))
  obtain ⟨mv,each⟩ := mv_observer_read_l V q cp
  obtain_dep ⟨D,hD,rD⟩ := mv_define_l B N q (mv_family_m (.bound 1) .newest) (mv_family_m_freeClosed _ _ rfl rfl)
  have de : (fun x : V.model.Domain => B.model.mem x.val D) = Mv_family_formula_d V.pair_l q :=
    funext fun x => propext ((rD x).trans (mv_family_sat_l V.pair_l V.zf.1
      ⟨Fin.cases x (fun _ => q),fun _ => q⟩ (.bound 1) .newest))
  have cert (K : V.world_m) (hK : Mv_family_formula_d V.pair_l q K.code) : K.zfc_d V.omega := by
    obtain_dep ⟨X,R,k,_⟩ := cp.2 K.code hK
    obtain ⟨rfl,rfl⟩ := smdl_unique_l V.pair_l K.spec k.model
    exact k
  let C := Gh_fixed_d B N
  have ns := gh_nonstandard_l (ZF.modelsKP V.zf) hw' sat
  have satK (K : V.world_m) := observer_saturated_l V NZ ns K
  have countK (K : V.world_m) := gh_enum_of_inj_l K.native_l.nonempty
    (Subtype.val : K.native_l.Domain → V.model.Domain) (fun _ _ e => Subtype.ext e) count
  refine_pack ⟨N,z,hN,w',hw',D,hD,?_,?_,?_⟩
  · exact Eq.mpr (congrArg (Mv_axioms_d V) de) mv
  · intro K hK
    exact each K ((congrFun de K.code) ▸ hK)
  · intro M
    change B.member_d C M ↔ ∃ K : V.world_m, (fun x : V.model.Domain => B.model.mem x.val D) K.code ∧
      N.reads_d V.pair_l K M
    rw [de,gh_sg_fixed_member_l hw N M]
    constructor
    -- 对外部成员的完整理论作溢出，再用同理论、同标准系统的前后法。
    · intro hM
      obtain_dep ⟨c,s,n⟩ := gh_family_code_l M hM.1
      let P := ZF.modelsKP (ZFC.models_zf_l (B.models_l c))
      obtain ⟨u,hu⟩ := ZF.exists_omega (ZFC.models_zf_l (B.models_l c))
      have t := gh_type_ssy_l P hu s (FirstOrder.Env.empty (M := native_l M))
      obtain ⟨a,ha⟩ := (gh_fixed_code_l N M hM _).mp t
      have finite := gh_sg_observer_finite_l hw V p q pnt hp M hM.1
      obtain_dep ⟨K,hK,hT⟩ := gh_observer_theory_l V NZ ns q a M.native_l ha finite
      have KZ := V.models_l (cert K hK)
      have W := ZF.modelsKP (ZFC.models_zf_l KZ)
      obtain ⟨v,hv⟩ := ZF.exists_omega (ZFC.models_zf_l KZ)
      obtain_dep ⟨e,⟨i,o⟩,m⟩ := gh_iso_l W P hv hu (satK K) s
        (fun Q => (gh_coded_ssy_l V ns K W Q).trans (gh_fixed_code_l N M hM Q).symm)
        (countK K) n hT
      exact ⟨K,hK,gh_sg_reads_l hw N M K e i o m⟩
    -- 内部世界的饱和性及标准系统同时由观察者的实际集合码给出。
    · rintro ⟨K,hK,h⟩
      have Z := V.models_l (cert K hK)
      obtain_dep ⟨e,i,o,m⟩ := mv_read_fun_l N M K h
      obtain ⟨f,hf⟩ := countK K
      have c : Gh_family_d B M.code := ⟨M,rfl,
        gh_zfc_wf_l SG_set.mem_wf M (gh_mem_models_l e o m Z),gh_mem_sat_l e i o m (satK K),e ∘ f,o.comp hf⟩
      exact ⟨c,M,rfl,fun P => (gh_mem_ssy_l e o m P).symm.trans
        (gh_coded_ssy_l V ns K (ZF.modelsKP (ZFC.models_zf_l Z)) P)⟩

/-- Gitman–Hamkins 复宇宙可组成复复宇宙。内外均满足原八条公理。 -/
theorem mm_model_exists_l :
    ∃ (w : SG_set.{u}) (hw : sg_structure.IsOmega w)
      (F : (SG_set.{u} → Prop) → Prop), Mm_axioms_d (gh_sg_m hw) F := by
  obtain ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l sg_project_zfc)
  obtain_dep ⟨N,z,hN,h⟩ := mm_sg_observed_l hw
  let B := gh_sg_m hw
  let C := Gh_fixed_d B N
  -- 观察者属于 C，因此这个单成员家族的整族观察仍由其成员提供。
  have hn : C N.code := ⟨hN,N,rfl,fun _ => Iff.rfl⟩
  refine ⟨w,hw,fun D => D = C,⟨⟨C,rfl⟩,?_,?_⟩⟩
  · rintro D rfl
    exact gh_sg_fixed_l hw N hN
  · rintro D rfl
    exact_pack ⟨C,rfl,N,z,hn,h⟩

end YesMetaZFC.SetTheory.Multiverse
