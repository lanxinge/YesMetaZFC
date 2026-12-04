import YesMetaZFC.Model.SetTheory.Multiverse.IteratedFamily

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
  obtain ⟨c,s,_⟩ := gh_family_code_l M hM
  have Z := ZFC.models_zf_l (B.models_l c)
  let K := ZF.modelsKP Z
  obtain ⟨ω,hω⟩ := ZF.exists_omega Z
  have ns := gh_nonstandard_l K hω s
  let A := { x : M.native_l.Domain // M.native_l.mem x ω ∧ ¬ Std_d x }
  obtain ⟨⟨a,ha⟩,na⟩ := omega_nonstd_l ns
  have pred (a : A) : ∃ b : A, M.native_l.mem b.val a.val := by
    rcases omega_cases_l K hω a.property.1 with h | ⟨b,hb,s⟩
    · exact (a.property.2 ⟨0,h⟩).elim
    · exact ⟨⟨b,hb,fun nb => a.property.2 ((std_succ_iff_l K.1 s).mpr nb)⟩,s.predecessor_mem⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice pred
  let f : Nat → A := Nat.rec ⟨a,ha,na⟩ (fun _ x => r x)
  obtain ⟨n,hn⟩ := Classical.axiomOfChoice
    (fun i : {x // B.model.mem x w} => gh_sg_num_std_l hw i.val i.property)
  let g (i : {x // B.model.mem x w}) : M.native_l.Domain := (f (n i)).val
  obtain ⟨q,hq,e⟩ := gh_sg_fun_l hw (X := w) (Y := M.carrier) g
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
  obtain ⟨M,rfl,Z,s,n⟩ := (hF c).mp hc
  have hM : Gh_family_d B M.code := ⟨M,rfl,Z,s,n⟩
  have e := (B.models_l Z).1
  obtain ⟨K,i,hi,_,_,b⟩ := gh_sg_encode_l hw M.native_l n
  let j (a : M.native_l.Domain) : {x // B.model.mem x w} := ⟨(i a).val,b _ (i a).property⟩
  obtain ⟨f,hf,_⟩ := gh_sg_inj_l hw (X := M.carrier) (Y := w) j
    (fun x y eq => hi (Subtype.ext (show (j x).val = (j y).val from congrArg Subtype.val eq)))
  refine ⟨M.carrier,M.rel,Z,⟨f,hf⟩,gh_sg_ill_l hw M hM,?_,?_,?_,?_,?_,
    (mv_obs_read_l B M M Z false).mpr (gh_sg_countability_l hw M Z s n),
    (mv_obs_read_l B M M Z true).mpr (gh_sg_mirage_l hw M Z hM)⟩
  · intro c Y T z a b
    let N : B.world_m := ⟨c,Y,T,z.model⟩
    obtain ⟨k,_⟩ := gh_sg_realizes_closed_l hw (N := N) Z hM
      ((mv_def_read_l I M).mp a) ((mv_defrel_read_l I M).mp b) z
    exact (hF N.code).mpr k
  · intro d Y T q a j k hE
    let N : B.world_m := ⟨d,Y,T,k⟩
    exact gh_sg_embedding_target_l hw M hM N q a j ((mv_emb_read_l B M N q a j).mp hE)
  · intro P S hP hS
    obtain ⟨Q,rfl,rfl⟩ := (mv_poset_read_l I M).mp hP
    obtain ⟨G,N,k,g,f,_⟩ := gh_sg_class_forcing_l hw M hM Q ((mv_pres_read_l Q e).mp hS)
    exact ⟨G,N.code,N.carrier,N.rel,N.spec,(hF N.code).mpr k,
      (mv_generic_read_l I Q).mpr g,(mv_ext_read_l Q e N).mpr f⟩
  · intro D hD R hR z hz p
    obtain ⟨O,pos⟩ := (mv_set_order_read_l I M e ⟨D,hD⟩ ⟨R,hR⟩ ⟨z,hz⟩).mp p
    obtain ⟨G,N,k,r,_⟩ := gh_sg_forcing_l hw M hM _ _ _ O pos
    exact ⟨G,N.code,N.carrier,N.rel,N.spec,(hF N.code).mpr k,
      (mv_set_ext_read_l I M N e ⟨D,hD⟩ ⟨R,hR⟩ ⟨z,hz⟩ G).mpr r⟩
  · intro D hD U hU u
    obtain ⟨q,z,h,k⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM ⟨D,hD⟩ ⟨U,hU⟩
      ((mv_ultrafilter_at_read_l I M ⟨D,hD⟩ ⟨U,hU⟩).mp u)
    exact ⟨q,(mv_ultrapower_read_l B M M z ⟨D,hD⟩ ⟨U,hU⟩ q).mpr h,
      (mv_constant_read_l B M M z ⟨D,hD⟩ ⟨U,hU⟩ ⟨U,hU⟩ q).mpr k⟩

end YesMetaZFC.SetTheory.Multiverse
