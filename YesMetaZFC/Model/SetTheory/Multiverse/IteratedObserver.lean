import YesMetaZFC.Model.SetTheory.Multiverse.IteratedFamily

section _merged_0_ObserverCertificate
/-! # 小图背景中的复宇宙证书

把已构造的八条公理逐条写入一阶证书，再加上观察者所需的逐世界可数性与下降链。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.SmallGraph
universe u

theorem gh_sg_num_std_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w) :
    Omega_std_d (M := sg_structure) w := by
  have K := ZF.modelsKP (ZFC.models_zf_l sg_project_zfc)
  intro a
  induction a using SG_set.mem_wf.induction with
  | h a ih =>
    intro ha
    rcases omega_cases_l K hw ha with z | ⟨b,hb,h⟩
    · exact ⟨0,z⟩
    · exact (std_succ_iff_l K.1 h).mpr (ih b h.predecessor_mem hb)

theorem gh_sg_ill_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code) : M.ill_founded_d w := by
  let B := gh_sg_m hw
  obtain_dep ⟨c,s,_⟩ := gh_family_code_l M hM
  have Z := ZFC.models_zf_l (B.models_l c)
  let K := ZF.modelsKP Z
  obtain ⟨ω,hω⟩ := ZF.exists_omega Z
  have ns := gh_nonstandard_l K hω s
  let A := { x : M.native_l.Domain // M.native_l.mem x ω ∧ ¬ Std_d x }
  obtain_dep ⟨⟨a,ha⟩,na⟩ := omega_nonstd_l ns
  have pred (a : A) : ∃ b : A, M.native_l.mem b.val a.val := by
    rcases omega_cases_l K hω a.property.1 with h | ⟨b,hb,s⟩
    · exact (a.property.2 ⟨0,h⟩).elim
    · exact ⟨⟨b,hb,fun nb => a.property.2 ((std_succ_iff_l K.1 s).mpr nb)⟩,s.predecessor_mem⟩
  obtain_dep ⟨r,hr⟩ := Classical.axiomOfChoice pred
  let f : Nat → A := Nat.rec ⟨a,ha,na⟩ (fun _ x => r x)
  obtain_dep ⟨n,hn⟩ := Classical.axiomOfChoice
    (fun i : {x // B.model.mem x w} => gh_sg_num_std_l hw i.val i.property)
  let g (i : {x // B.model.mem x w}) : M.native_l.Domain := (f (n i)).val
  obtain_dep ⟨q,hq,e⟩ := gh_sg_fun_l hw (X := w) (Y := M.carrier) g
  refine ⟨q,hq,fun i j x y step ix jy => ?_⟩
  obtain ⟨i',rfl,rfl⟩ := (e i x).mp ix
  obtain ⟨j',rfl,rfl⟩ := (e j y).mp jy
  have he := num_injective_l (ZF.modelsKP B.zf) (hn j')
    (show Num_d (n i'+1) j'.val from ⟨i'.val,hn i',step⟩)
  change M.native_l.mem (f (n j')).val (f (n i')).val
  rw [he]
  exact hr (f (n i'))

theorem gh_sg_observer_certificate_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (p : SG_set.{u})
    (hF : ∀ c, Mv_family_formula_d (gh_sg_m hw).pair_l p c ↔ Gh_family_d (gh_sg_m hw) c)
    {k : SG_set.{u}} (hk : Gh_family_d (gh_sg_m hw) k) :
    Mv_observer_formula_d (gh_sg_m hw).pair_l w p := by
  let B := gh_sg_m hw
  let I := B.pair_l
  refine ⟨⟨k,(hF k).mpr hk⟩,fun c hc => ?_⟩
  obtain_dep ⟨M,rfl,Z,s,n⟩ := (hF c).mp hc
  have hM : Gh_family_d B M.code := ⟨M,rfl,Z,s,n⟩
  have e := (B.models_l Z).1
  obtain_dep ⟨K,i,hi,_,_,b⟩ := gh_sg_encode_l hw M.native_l n
  let j (a : M.native_l.Domain) : {x // B.model.mem x w} := ⟨(i a).val,b _ (i a).property⟩
  obtain_dep ⟨f,hf,_⟩ := gh_sg_inj_l hw (X := M.carrier) (Y := w) j
    (fun x y eq => hi (Subtype.ext (show (j x).val = (j y).val from congrArg Subtype.val eq)))
  refine_pack ⟨M.carrier,M.rel,Z,⟨f,hf⟩,gh_sg_ill_l hw M hM,?_,?_,?_,?_,?_,
    (mv_obs_read_l B M M Z false).mpr (gh_sg_countability_l hw M Z s n),
    (mv_obs_read_l B M M Z true).mpr (gh_sg_mirage_l hw M Z hM)⟩
  · intro c Y T z a b
    let N : B.world_m := ⟨c,Y,T,z.model⟩
    obtain_dep ⟨k,_⟩ := gh_sg_realizes_closed_l hw (N := N) Z hM
      ((mv_def_read_l I M).mp a) ((mv_defrel_read_l I M).mp b) z
    exact (hF N.code).mpr k
  · intro d Y T q a j k hE
    let N : B.world_m := ⟨d,Y,T,k⟩
    exact gh_sg_embedding_target_l hw M hM N q a j ((mv_emb_read_l B M N q a j).mp hE)
  · intro P S hP hS
    obtain ⟨Q,rfl,rfl⟩ := (mv_poset_read_l I M).mp hP
    obtain_dep ⟨G,N,k,g,f,_⟩ := gh_sg_class_forcing_l hw M hM Q ((mv_pres_read_l Q e).mp hS)
    exact_pack ⟨G,N.code,N.carrier,N.rel,N.spec,(hF N.code).mpr k,
      (mv_generic_read_l I Q).mpr g,(mv_ext_read_l Q e N).mpr f⟩
  · intro D hD R hR z hz p
    obtain_dep ⟨O,pos⟩ := (mv_set_order_read_l I M e ⟨D,hD⟩ ⟨R,hR⟩ ⟨z,hz⟩).mp p
    obtain_dep ⟨G,N,k,r,_⟩ := gh_sg_forcing_l hw M hM _ _ _ O pos
    exact_pack ⟨G,N.code,N.carrier,N.rel,N.spec,(hF N.code).mpr k,
      (mv_set_ext_read_l I M N e ⟨D,hD⟩ ⟨R,hR⟩ ⟨z,hz⟩ G).mpr r⟩
  · intro D hD U hU u
    obtain_dep ⟨q,z,h,k⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM ⟨D,hD⟩ ⟨U,hU⟩
      ((mv_ultrafilter_at_read_l I M ⟨D,hD⟩ ⟨U,hU⟩).mp u)
    exact ⟨q,(mv_ultrapower_read_l B M M z ⟨D,hD⟩ ⟨U,hU⟩ q).mpr h,
      (mv_constant_read_l B M M z ⟨D,hD⟩ ⟨U,hU⟩ ⟨U,hU⟩ q).mpr k⟩

end YesMetaZFC.SetTheory.Multiverse
end _merged_0_ObserverCertificate

section _merged_1_IteratedObserver
/-! # 保持有限参数的饱和观察者

先取自然数超幂，再取包含指定对角像的可数可计算饱和初等壳。
标记参数的公式在小图背景及观察者中有同一真值。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project FirstOrderSemantics Internal Model.SmallGraph
open Logic FirstOrder
universe u v

noncomputable def Gh_points_d (H : SetTheory.Structure.{u}) (N : SetTheory.Structure.{v}) {n}
    (a : Fin n → H.Domain) (b : Fin n → N.Domain) : Prop :=
  ∀ (φ : Definitional.Project.Formula 1 n), φ.FreeClosed → ∀ x y,
    φ.satisfies (⟨a,x⟩ : SetTheory.Env H n) ↔ φ.satisfies (⟨b,y⟩ : SetTheory.Env N n)

private theorem gh_reduct_pe_l {M : FirstOrder.Structure.{0,0,0,u} ℒ}
    {N : FirstOrder.Structure.{0,0,0,v} ℒ} (j : Str_emb M N) (elem : j.Elementary_m)
    (hM : Extensional (reduct M)) (hN : Extensional (reduct N)) :
    Pe_d (M := reduct M) (N := reduct N) (j.map .set) := by
  intro n φ cl ρ
  let ν := native_env_l (ℳ := M) ρ
  let f := fun i => j.map .set (ρ.free i)
  have a := formula_correct hM φ cl ν ρ.free
  have b := formula_correct hN φ cl (ν.map j.map) f
  have h : projectEnv (ν.map j.map) f = image_env_l (N := reduct N) (j.map .set) ρ := by
    exact congrArg (fun g => (⟨g,f⟩ : SetTheory.Env (reduct N) n)) (funext fun i =>
      congrArg (j.map .set) (native_bound_l (ℳ := M) ρ.bound i))
  rw [show projectEnv ν ρ.free = ρ from project_native_l ρ] at a
  rw [h] at b
  exact a.symm.trans ((elem (fo_formula φ cl) ν).trans b)

theorem gh_sg_pointed_observer_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {n : Nat} (a : Fin n → SG_set.{u}) :
    ∃ N : (gh_sg_m hw).world_m, Gh_family_d (gh_sg_m hw) N.code ∧
      ∃ b : Fin n → N.native_l.Domain, Gh_points_d sg_structure N.native_l a b := by
  let H := sg_structure.{u}
  let M := model_l H
  have Z : Theory.Models M (fo_theory ZFC) := model_models_l sg_project_zfc
  obtain_dep ⟨U,hU,tail⟩ := Ultrapower.tail_ultrafilter_l
  let P := Ultrapower.structure_m M U
  let j := Ultrapower.diagonal_m M U hU.1
  have e : j.Elementary_m := Ultrapower.diagonal_elementary_m M U hU (Ultrapower.choice_witness_l M U)
  have PZ := (j.elementary_models_iff_m e (fo_theory ZFC)).mp Z
  let f (k : Nat) : P.Carrier .set := if h : k < n then j.map .set (a ⟨k,h⟩) else j.map .set w
  obtain_dep ⟨A,elem,seed,sat,cnt⟩ := gh_countable_hull_l P (gh_power_saturated_l M hU tail) f
  let A₀ := A.structure_m
  have AZ := gh_reduct_zfc_l A₀ ((A.models_iff_m elem (fo_theory ZFC)).mpr PZ)
  obtain_dep ⟨N,g,gi,go,gm,_⟩ := gh_sg_encode_l hw (reduct A₀) cnt
  have NZ := gh_mem_models_l g go gm AZ
  have h : Gh_family_d (gh_sg_m hw) N.code := ⟨N,rfl,gh_zfc_wf_l SG_set.mem_wf N NZ,
    gh_mem_sat_l g gi go gm (gh_reduct_sat_l A₀ sat),by
      obtain_dep ⟨c,hc⟩ := cnt
      exact ⟨g ∘ c,go.comp hc⟩⟩
  let b (i : Fin n) : (reduct A₀).Domain := ⟨j.map .set (a i),by
    simpa only [f,dite_eq_left i.isLt] using seed i.val⟩
  refine ⟨N,h,g ∘ b,fun φ cl x y => ?_⟩
  let ρ : SetTheory.Env H n := ⟨a,x⟩
  obtain ⟨v⟩ := (reduct A₀).nonempty
  let τ : SetTheory.Env (reduct A₀) n := ⟨b,fun _ => v⟩
  have Pext := (gh_reduct_zfc_l P PZ).1
  have E₁ := gh_reduct_pe_l j e sg_project_zfc.1 Pext φ cl ρ
  have E₂ := gh_reduct_pe_l A.incl_m elem AZ.1 Pext φ cl τ
  have E₃ := formula_image_l g go gm φ τ
  have E₄ := Formula.closed_env_l φ cl
    (ρ := image_env_l (N := reduct P) (j.map .set) ρ)
    (η := image_env_l (N := reduct P) (A.incl_m.map .set) τ) rfl
  have E₅ := Formula.closed_env_l φ cl (ρ := image_env_l (N := N.native_l) g τ)
    (η := ⟨g ∘ b,y⟩) rfl
  exact E₁.trans (E₄.trans (E₂.symm.trans (E₃.trans E₅)))

end YesMetaZFC.SetTheory.Multiverse
end _merged_1_IteratedObserver
