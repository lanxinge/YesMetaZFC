import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalWitnessHull

/-! # 增加谓词后保留原来的见证壳

新谓词的第零列逐项保存旧谓词。在极限宏层内，把一个局部证书用到的
所有零号有序对放到更早的同一层里。于是新语言仍可用一个存在式核验旧证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

private set_predicate Rwc_strip_d / rwc_strip_m (U D V F) in M using (Extensional M) :=
  ⟪(∀ v ∈ D, v ∈ U) ∧ ∀ v ∈ U, ∃ w ∈ V, ra_tag_sat_l[0] (V,w,v) ∧ (v ∈ D ↔ w ∈ F)⟫

theoremₛ ra_tag_delta_l {d} (j : Nat) (V w v : Term d) : (ra_tag_m j V w v).IsDelta0 :=
  .existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))

private theoremₛ rwc_strip_delta_l {d} (U D V F : Term d) : (rwc_strip_m U D V F).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) (.forallMem _ (.existsMem _
    (.conj (ra_tag_delta_l ..) (.iff (.mem ..) (.mem ..)))))

theoremₛ Ra_tag_d.mono_l {n} (tag : Ra_tag_d n V w v) (vy : M.MemberSubset V Y) :
    Ra_tag_d n Y w v := by
  obtain_dep ⟨i,iv,num,h⟩ := tag
  exact ⟨i,vy i iv,num,h⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (lim : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y) (dst : Spred_d I e Y E S)
    (ce : Ra_closed_d E Y) (old : Rnm_tagged_d 0 Y B E)
local_alias "N₀" => smdl_structure_l I (R := S) dst.1.2.1
include lim ly dst ce old

private theoremₛ rwc_strip_iff_l (uy : M.mem U Y) :
    Ra_cut_d B U D ↔ ∃ V F : N₀.Domain, Ra_cut_d E V.val F.val ∧ Rwc_strip_d U D V.val F.val := by
  have ty := ja_value_trans_l K ly
  constructor
  · intro cut
    obtain_dep ⟨a,ab,V,lv,uv⟩ := (ja_limit_l K lim ly U).mp uy
    have vy := ja_value_mem_l K ab lv ly
    have cv := (ja_value_closed_l K (lim.1.mem ab) lv).1
    obtain_dep ⟨F,cap⟩ := ra_cut_exists_l k E V
    refine ⟨⟨V,vy⟩,⟨F,ce.2 _ vy _ cap⟩,cap,fun v h => ((ra_cut_iff_l.mp cut v).mp h).1,?_⟩
    intro v vu
    obtain_dep ⟨w,wv,tag⟩ := cv.tag_l k 0 (ja_value_trans_l K lv U uv v vu)
    exact ⟨w,wv,tag,((ra_cut_iff_l.mp cut v).trans (and_iff_right vu)).trans
      ((old _ (ty U uy v vu) _ (ty _ vy _ wv) (tag.mono_l (ty _ vy))).symm.trans
        ((ra_cut_iff_l.mp cap w).trans (and_iff_right wv)).symm)⟩
  · rintro ⟨V,F,cap,du,test⟩
    refine ra_cut_iff_l.mpr fun v => (and_iff_right_of_imp (du v)).symm.trans (and_congr_right fun vu => ?_)
    obtain_dep ⟨w,wv,tag,h⟩ := test v vu
    exact h.trans (((ra_cut_iff_l.mp cap w).trans (and_iff_right wv)).trans
      (old v (ty _ uy _ vu) _ (ty _ V.property _ wv) (tag.mono_l (ty _ V.property))))

private noncomputable def rwc_body_m {d} (x U D R W u a i s V F : Term d) : Formula 1 d :=
  .conj (pr_cut_m V F) (.conj (pr_base_m (rwc_strip_m U D V F))
    (pr_base_m (ra_swc_m x U D R W u a i s)))

derive_free_closed rwc_body_m

omit lim ly ce old in
set_option backward.isDefEq.respectTransparency false in
private theoremₛ rwc_body_sat_l (ty : M.TransitiveSet Y) {d} (η : Env N₀ d)
    (x U D R W u a i s V F : Term d) :
    Formula.satisfies η (rwc_body_m x U D R W u a i s V F) ↔ Ra_cut_d E (V.eval η).val (F.eval η).val ∧
      Rwc_strip_d (U.eval η).val (D.eval η).val (V.eval η).val (F.eval η).val ∧
      Ra_swc_d k (x.eval η).val (U.eval η).val (D.eval η).val (R.eval η).val (W.eval η).val
        (u.eval η).val (a.eval η).val (i.eval η).val (s.eval η).val := by
  rw [rwc_body_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l _ k dst ty,
    Formula.satisfies_conj_iff, pr_base_sat_l _ k dst ty _ _ (rwc_strip_delta_l ..),
    pr_base_sat_l _ k dst ty _ _ (ra_swc_delta_l ..)]
  exact and_congr Iff.rfl (and_congr (by simpa only [pr_eval_l] using
    (rwc_strip_sat_l Z.1 (pr_env_l _ (hs := dst) η) U D V F)) (by simpa only [pr_eval_l] using
    (ra_swc_sat_l k (pr_env_l _ (hs := dst) η) x U D R W u a i s)))

private noncomputable def rwc_witness_m : Formula 1 5 :=
  rt_exists_m 6 (rwc_body_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest)

omit lim ly dst ce old in
private theoremₛ rwc_witness_closed_l : rwc_witness_m.FreeClosed :=
  (rt_exists_closed_l _).mpr (rwc_body_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

omit lim ly dst ce old in
private theoremₛ rwc_witness_sigma_l : Pr_sigma1_d rwc_witness_m :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.bounded
    (.conj (.cut ..) (.conj (.pure (rwc_strip_delta_l ..)) (.pure (ra_swc_delta_l ..))))))))))

variable (hw : M.IsOmega ω) (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
include hw hs cl

private theoremₛ rwc_witness_read_l (η : Env N₀ 5)
    (ha : Ss1_formula_d I ω (η.bound 2).val n F r) (iw : M.mem (η.bound 3).val ω) :
    Formula.satisfies η rwc_witness_m ↔ Ssk_wit_d I ω c Y (η.bound 1).val (η.bound 2).val
      (η.bound 3).val (η.bound 4).val (η.bound 0).val := by
  simp only [rwc_witness_m, rt_exists_m, Formula.satisfies_exists_iff, rwc_body_sat_l Z dst (ja_value_trans_l K ly)]
  rw [ja_s1_witness_cert_l Z hw lim.1 ly hs cl ha (η.bound 2).property (η.bound 1).property iw (η.bound 0).property]
  refine exists_congr fun U => exists_congr fun D => exists_congr fun R => exists_congr fun W => ?_
  exact ⟨fun ⟨V,F,cap,read,cert⟩ => ⟨(rwc_strip_iff_l Z lim ly dst ce old U.property).mpr
    ⟨V,F,cap,read⟩,cert⟩,fun ⟨cut,cert⟩ => by
      obtain ⟨V,F,cap,read⟩ := (rwc_strip_iff_l Z lim ly dst ce old U.property).mp cut
      exact ⟨V,F,cap,read,cert⟩⟩

theoremₛ Rw_hull_d.forget_l (h : Rw_hull_d k ω e Y H) : Rw_hull_d k ω c Y H := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rintro u uh a n F r ha i iw s sh ⟨x,xy,yes⟩
  have ah := rd_sformula_mem_l Z hw h.2.2.1 h.2.1 ha.1
  let η : Env N₀ 4 := ⟨fun j => [⟨u,h.1 _ uh⟩,⟨a,h.1 _ ah⟩,⟨i,h.1 _ (h.2.1 i iw)⟩,⟨s,h.1 _ sh⟩].get j,
    fun _ => ⟨x,xy⟩⟩
  have args : ∀ j, M.mem (η.bound j).val H :=
    Fin.cases uh (Fin.cases ah (Fin.cases (h.2.1 i iw) (Fin.cases sh (fun j => j.elim0))))
  have read (z : N₀.Domain) : Formula.satisfies (η.push z) rwc_witness_m ↔ Ssk_wit_d I ω c Y u a i s z.val :=
    rwc_witness_read_l Z lim ly dst ce old hw hs cl (η.push z) ha iw
  obtain ⟨z,zh,hz⟩ := h.witnesses_l Z hw dst (ja_value_trans_l K ly)
    rwc_witness_sigma_l rwc_witness_closed_l η args ⟨⟨x,xy⟩,(read _).mpr yes⟩
  exact ⟨z.val,zh,(read z).mp hz⟩

end YesMetaZFC.SetTheory.InnerModel
