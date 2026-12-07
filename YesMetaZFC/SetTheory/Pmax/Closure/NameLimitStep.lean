import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisionPrepare
import YesMetaZFC.SetTheory.Pmax.Closure.SeededLowerBound

/-! # 同一准备行内反射带指定种子的真实极限步 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private noncomputable def co_limit_data_body_l : Formula 1 16 :=
  cl_limit_step_data_m (.bound 5) (.bound 6) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)
    (.bound 15) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

private theorem co_limit_data_closed_l : co_limit_data_body_l.FreeClosed :=
  cl_limit_step_data_closed_l _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem co_limit_data_delta_l : co_limit_data_body_l.IsDelta0 :=
  cl_limit_step_data_delta_l (.bound 5) (.bound 6) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)
    (.bound 15) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

private noncomputable def co_limit_data_form_l : Kh_form_m 12 :=
  .existsE (.existsE (.existsE (.existsE (Kh_form_m.of_formula_l co_limit_data_body_l co_limit_data_closed_l))))

private noncomputable def co_limit_refl_slots_l : Fin 7 → Fin 12 := fun j => [1,2,3,4,0,0,10].get j

private noncomputable def co_limit_step_form_l : Kh_form_m 11 :=
  .existsE (.conj (co_decision_rename_m co_name_stage_form_l co_limit_refl_slots_l) co_limit_data_form_l)

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
private theorem co_limit_step_truth_l {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y)
    (v : Fin 11 → M.Domain) (own : ∀ j, P (v j)) :
    Kh_truth_d A P co_limit_step_form_l v ↔
      ∃ q, P q ∧ Co_name_stage_bit_d P A (v 0) (v 1) (v 2) (v 3) q q (v 9) ∧
        ∃ D, P D ∧ ∃ J, P J ∧ ∃ a, P a ∧ ∃ κ, P κ ∧
          Cl_limit_step_data_d (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) (v 10) q D J a κ := by
  rw [co_limit_step_form_l,Kh_truth_d]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  rw [Kh_truth_d]
  have slots : (fun j => Fin.cases q v (co_limit_refl_slots_l j)) =
      (fun j : Fin 7 => [v 0,v 1,v 2,v 3,q,q,v 9].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))
  have bit := co_decision_rename_sat_l A P co_name_stage_form_l co_limit_refl_slots_l (Fin.cases q v)
  rw [slots] at bit
  have used : ∀ j : Fin 7, P ([v 0,v 1,v 2,v 3,q,q,v 9].get j) :=
    Fin.cases (own 0) (Fin.cases (own 1) (Fin.cases (own 2) (Fin.cases (own 3)
      (Fin.cases hq (Fin.cases hq (Fin.cases (own 9) (fun j => j.elim0)))))))
  refine and_congr (bit.trans (co_name_stage_bit_truth_l Z.1 tr A (v 0) (v 1) (v 2) (v 3) q q (v 9) used)) ?_
  have form : Kh_truth_d A P co_limit_data_form_l (Fin.cases q v) ↔
      ∃ D, P D ∧ ∃ J, P J ∧ ∃ a, P a ∧ ∃ κ, P κ ∧
        Kh_truth_d A P (Kh_form_m.of_formula_l co_limit_data_body_l co_limit_data_closed_l)
          (Fin.cases κ (Fin.cases a (Fin.cases J (Fin.cases D (Fin.cases q v))))) := Iff.rfl
  refine form.trans ?_
  apply exists_congr
  intro D
  apply and_congr_right
  intro d
  apply exists_congr
  intro J
  apply and_congr_right
  intro j
  apply exists_congr
  intro a
  apply and_congr_right
  intro b
  apply exists_congr
  intro κ
  apply and_congr_right
  intro k
  let w : Fin 16 → M.Domain := Fin.cases κ (Fin.cases a (Fin.cases J (Fin.cases D (Fin.cases q v))))
  let ρ : Env M 16 := ⟨w,fun _ => q⟩
  have all : ∀ i, P (w i) := Fin.cases k (Fin.cases b (Fin.cases j (Fin.cases d (Fin.cases hq own))))
  have read : Formula.satisfies ρ co_limit_data_body_l ↔
      Cl_limit_step_data_d (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 8) (v 10) q D J a κ :=
    cl_limit_step_data_sat_l K ρ (.bound 5) (.bound 6) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13)
      (.bound 15) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  exact (kh_delta0_truth_l Z.1 A tr co_limit_data_body_l co_limit_data_closed_l
    co_limit_data_delta_l w all hq).trans read

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 同一准备行对给定的内部可数子链取得真实严格下界。
    指定正集的后继滤子和每个根的末档案同时属于反射出的下界。 -/
theorem Co_prepared_q_d.name_limit_step_l
    {ω Ω Λ m B₀ K₀ z A H t f g B R X p₀ u x δ a E F N J V i Y L S α p : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I₀ Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I₀ c)
    (Λm : M.mem Λ m) (meas : Measurable_d I₀ m) (baire : Baire_d I₀ ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A B₀) (hH : H_d I₀ Ω H) (zw : M.mem z ω) (tw : M.mem t ω)
    (index : Kc_index_d I₀ ω f g) (ord : Co_pmax_poset_d Z₀ ω Ω z B R)
    (codes : ∀ r s, Rd_entry_d r s R ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b r s t)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J V)
    (chain : M.IsSetFunction I₀ E) (dom : M.IsDomainOf I₀ ω E)
    (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J) (sy : M.mem S Y) (pos : Id_pos_d δ L S)
    (ip : Rd_entry_d i p E) (aκ : M.mem α Q.k.val)
    (eH : Kh_counted_in_d Q.D ω E) (dH : Kh_counted_in_d Q.D ω δ) (sH : Kh_counted_in_d Q.D ω S)
    {w₀ : Fin 19 → M.Domain} (prior : Cl_limit_record_d ω z δ a p w₀) (jH : Kh_counted_in_d Q.D ω (w₀ 14)) :
    ∃ q, ∃ P : Co_pmax_condition_d Z₀ ω Ω z q, Kh_counted_in_d Q.D ω q ∧ M.mem α P.k.val ∧
      (∀ j r, Rd_entry_d j r E → ∀ U : Co_pmax_condition_d Z₀ ω Ω z r,
        Co_pmax_lt_d Z₀ U P ∧ Cl_saved_archive_d P.D ω z P.k.val P.a.val P.J.val r) ∧
      ∃ s, M.mem s P.k.val ∧ M.SuccessorOf s δ ∧ ∃ w : Fin 19 → M.Domain,
        (∀ j, M.mem (w j) P.D) ∧ Cl_limit_record_d ω z P.k.val P.a.val p w ∧ w 18 = P.J.val ∧
        ∃ U g S', Rd_entry_d s U (w 5) ∧ M.mem S U ∧ It_map_d (w 4) z δ (w₀ 14) ∧
          Rd_entry_d (w 7) δ (w₀ 14) ∧
          It_map_d (w 4) δ P.k.val g ∧ Rd_entry_d S S' g ∧ M.mem δ S' := by
  let K₁ := ZF.modelsKP Z₀
  have wΩ := cl_omega_below_hartogs_l K₁ hw hΩ
  have lim := co_hartogs_omega_limit_l K₁ hw hΩ
  obtain ⟨q₀,code₀⟩ := Q.code
  let P₀ := Q.condition_l CM (p := q₀) code₀
  have hh := cl_condition_height_l Z₀ P₀
  have kΩ := co_critical_countable_l Z₀ hΩ Q.transitive Q.count hh.2.2.1 Q.k.property
  have aΩ := hΩ.1.transitive Q.k.val kΩ α aκ
  have aH := co_below_height_counted_l CM P₀ aκ
  obtain_dep ⟨r,tag,rE⟩ := ip
  obtain_dep ⟨j,jr,pj⟩ := (kpair_union_l M tag p).mpr (.inr rfl)
  have pH := ((eH.transitive_l rE).transitive_l jr).transitive_l pj
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z zw) zero
  obtain_dep ⟨wh,fh,gh⟩ := co_name_stage_index_l Z₀ hw lim wΩ hH index elem
  let v : Fin 11 → M.Domain := fun j => [ω,z,f,g,α,E,p,δ,S,t,w₀ 14].get j
  have own : ∀ j, Kh_counted_in_d Q.D ω (v j) :=
    Fin.cases wh (Fin.cases (wh.transitive_l zw) (Fin.cases fh (Fin.cases gh (Fin.cases aH (Fin.cases eH
      (Fin.cases pH (Fin.cases dH (Fin.cases sH (Fin.cases (wh.transitive_l tw) (Fin.cases jH (fun i => i.elim0)))))))))))
  have hc {x : M.Domain} (hx : Kh_counted_in_d Q.D ω x) : Hmem_d I₀ Ω x := by
    obtain_dep ⟨T,_,g,_,cover⟩ := hx
    exact (kc_cover_hmem_l Z₀ hΩ wΩ).mp ⟨T,g,cover⟩
  have trH := ZF.h_transitive_l I₀ Z₀ hH
  have tr : ∀ y, Hmem_d I₀ Ω y → ∀ z, M.mem z y → Hmem_d I₀ Ω z :=
    fun y hy z hz => (hH z).mp (trH y ((hH y).mpr hy) z hz)
  obtain_dep ⟨q,P,data⟩ := h.limit_step_data_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
    chain dom iy iL sy pos aΩ ⟨r,tag,rE⟩ prior
  have qp := co_condition_hc_l Z₀ hw lim wΩ hH P
  have slots := Rt_tuple_d.members_l P.code trH qp
  have d : Hmem_d I₀ Ω P.D := (hH _).mp (slots 0)
  have j : Hmem_d I₀ Ω P.J.val := (hH _).mp (slots 1)
  have b : Hmem_d I₀ Ω P.a.val := (hH _).mp (slots 2)
  have self := ord.order.refl q ((ord.carrier q).mpr ⟨P⟩)
  have bit := (co_name_ground_label_l Z₀ hw lim wΩ hH baire sub).mpr ((codes q q).mp self)
  have sat := (co_limit_step_truth_l Z₀ A tr v (fun j => hc (own j))).mpr
    ⟨q,(hH _).mp qp,bit,P.D,d,P.J.val,j,P.a.val,b,P.k.val,tr _ d _ P.k.property,data⟩
  obtain_dep ⟨q',qq,isP,D,_,J₀,_,a',_,κ,_,tuple,height,high,archives,seed⟩ :=
    (co_limit_step_truth_l Z₀ Q.A₀ (fun _ h _ m => h.transitive_l m) v own).mp
      ((elem 11 co_limit_step_form_l v own).mpr sat)
  have read := co_name_stage_label_l Z₀ hw lim wΩ hΩ hH baire sub zw index elem
  have eqP := (codes q' q').mpr ((read q' q' t qq qq tw).mp isP)
  obtain ⟨P'⟩ := (ord.carrier q').mp (ord.relation.2 q' q' eqP).1
  have eq := rt_tuple_inj_l tuple P'.code
  have eD : D = P'.D := congrFun eq 0
  have eJ : J₀ = P'.J.val := congrFun eq 1
  have ea : a' = P'.a.val := congrFun eq 2
  have ht : Cl_upper_height_d P'.D ω κ := eD ▸ height
  have ek := cl_upper_height_unique_l Z₀ ht (cl_condition_height_l Z₀ P')
  subst D J₀ a' κ
  refine_pack ⟨q',P',qq,high,?_,?_⟩
  · intro j r jr U
    obtain_dep ⟨r',_,jr',cnt,saved⟩ := archives j ((dom j).mpr ⟨r,jr⟩)
    have eq := chain.2 j r' r jr' jr
    subst r'
    exact ⟨cl_saved_exact_strength_l Z₀ wf hw U P' cnt saved,saved⟩
  · obtain_dep ⟨s,sk,succ,w,wD,record,ideal,U,_,sU,SU,_,zf,kf⟩ := seed
    obtain_dep ⟨p',Root,_,_,ip',_⟩ := h.row i Y L iy iL
    have eq := chain.2 i p' p ip' ⟨r,tag,rE⟩
    subst p'
    obtain_dep ⟨j,S',dj,SS',dS'⟩ := cl_limit_record_seed_image_l CM wf hw zero Root record succ sk sU SU zf kf
    exact_pack ⟨s,sk,succ,w,wD,record,ideal,U,j,S',sU,SU,zf,kf,dj,SS',dS'⟩

end YesMetaZFC.SetTheory.Pmax
