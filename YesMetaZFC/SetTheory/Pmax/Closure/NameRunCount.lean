import YesMetaZFC.SetTheory.Pmax.Closure.NameScheduledLimit
import YesMetaZFC.SetTheory.Pmax.Closure.NativeHCFamily

/-! # 准备行内短运行图的完整可数证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private def cl_name_pair_body_l : Formula 1 3 :=
  kpair0_m .newest (.bound 1) (.bound 2)

private theorem cl_name_pair_closed_l : cl_name_pair_body_l.FreeClosed :=
  kpair0_m_freeClosed _ _ _ rfl rfl rfl

private def cl_name_pair_form_l : Kh_form_m 2 :=
  .existsE (Kh_form_m.of_formula_l cl_name_pair_body_l cl_name_pair_closed_l)

private theorem cl_name_pair_truth_l (ext : Extensional M) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) {a b : M.Domain} (ah : P a) (bh : P b) :
    Kh_truth_d A P cl_name_pair_form_l (Fin.cases a (fun _ => b)) ↔
      ∃ r, P r ∧ KPair_d M r a b := by
  change (∃ r, P r ∧ Kh_truth_d A P (Kh_form_m.of_formula_l cl_name_pair_body_l cl_name_pair_closed_l)
    (Fin.cases r (Fin.cases a (fun _ => b)))) ↔ _
  refine exists_congr fun r => and_congr_right fun rh => ?_
  let v : Fin 3 → M.Domain := Fin.cases r (Fin.cases a (fun _ => b))
  let ρ : Env M 3 := ⟨v,fun _ => r⟩
  exact (kh_delta0_truth_l ext A tr cl_name_pair_body_l cl_name_pair_closed_l (kpair0_delta_l ..) v
    (Fin.cases rh (Fin.cases ah (fun _ => bh))) rh).trans (kpair0_sat_l ext ρ .newest (.bound 1) (.bound 2))

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 原准备行收回两个内部 HC 坐标的实际有序对及其内部计数证书。 -/
theorem Co_prepared_q_d.name_pair_counted_l {ω Ω A z X p₀ u x H a b r : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (ah : Kh_counted_in_d Q.D ω a) (bh : Kh_counted_in_d Q.D ω b) (tag : KPair_d M r a b) :
    Kh_counted_in_d Q.D ω r := by
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have lim := co_hartogs_omega_limit_l K hw hΩ
  obtain ⟨o,o0,ow⟩ := hw.1.1
  have oz := Z.1.eq_of_same_members o z fun y => iff_of_false (o0 y) (zero y)
  subst o
  have hc {x} (h : Kh_counted_in_d Q.D ω x) : Hmem_d I Ω x := by
    obtain ⟨T,_,f,_,cover⟩ := h
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cover⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have rh := (hH r).mp (ZF.h_kpair_limit_l Z hw lim wΩ hH ((hH a).mpr (hc ah)) ((hH b).mpr (hc bh)) tag)
  have sat := (cl_name_pair_truth_l Z.1 A tr (hc ah) (hc bh)).mpr ⟨r,rh,tag⟩
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z ow) zero
  obtain ⟨r',rh',tag'⟩ := (cl_name_pair_truth_l Z.1 Q.A₀ (fun _ h _ m => h.transitive_l m) ah bh).mp
    ((elem 2 cl_name_pair_form_l (Fin.cases a (fun _ => b)) (Fin.cases ah (fun _ => bh))).mpr sat)
  exact kpair_unique_l M Z.1 tag' tag ▸ rh'

/-- 短运行图的值逐项有内部可数证书时，整张图在同一准备行内遗传可数。
    适用于极限初段及任意已登记的条件、正集枚举等函数列。 -/
theorem Co_prepared_q_d.name_run_seq_counted_l {ω Ω A z X p₀ u x H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    {β C : W[Q.src,Q.R].Domain} (βκ : W[Q.src,Q.R].mem β Q.k)
    (seq : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C β)
    (values : ∀ i p : W[Q.src,Q.R].Domain, Rd_entry_d i p C → Kh_counted_in_d Q.D ω p.val) :
    Kh_counted_in_d Q.D ω C.val := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have nw : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have wκ := cl_omega_below_hartogs_l k Q.omega Q.height
  have uω : Sc_uniform_schema_d W Q.w := fun φ ρ A sub all =>
    co_branch_uniform_l k lim Q.circle.branch φ ρ A (fun x hx => Q.height.1.transitive Q.w wκ x (sub x hx)) all
  obtain ⟨D,j,grid,jinj⟩ := co_ad_nat_index_l Z k sep e ei full Q.omega nw
  have prod := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  have bcnt := (Q.height.2 β seq.1).mp βκ
  have cnt := cl_native_graph_count_l k (Q.omega.isOrdinal k) bcnt seq.2.1 seq.2.2
  obtain ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  have cover (r T f : W.Domain) : Kc_cover_d Q.w T f r ↔ Kc_cover_d ω T.val f.val r.val := by
    let ρ : Env W 4 := ⟨fun i => [Q.w,T,f,r].get i,fun _ => r⟩
    have read := (kc_cover_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((smem_delta_image_l I Q.src Q.transitive (kc_cover_delta_l ..) ρ).trans
        (kc_cover_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
    change Kc_cover_d Q.w T f r ↔ Kc_cover_d Q.w.val T.val f.val r.val at read
    simpa only [Q.omega_eq] using read
  obtain ⟨T,f,tf⟩ := cl_native_hc_family_l k Q.omega Q.height uω Q.circle.choice prod jinj cnt (by
    intro r rc
    obtain ⟨i,p,tag⟩ := seq.2.1.1 r rc
    have ip : Rd_entry_d i p C := ⟨r,tag,rc⟩
    have ib := (seq.2.2 i).mpr ⟨p,ip⟩
    have iκ := (smem_member_l I Q.src.1 Q.src.2 i Q.k).mp (Q.height.1.transitive β βκ i ib)
    have ih := co_below_height_counted_l CM P iκ
    obtain ⟨T,tD,f,fD,cert⟩ := Q.name_pair_counted_l CM hw zero hΩ hH ih (values i p ip)
      (image_kpair_l e full tag)
    exact ⟨⟨T,tD⟩,⟨f,fD⟩,(cover r ⟨T,tD⟩ ⟨f,fD⟩).mpr cert⟩)
  exact ⟨T.val,T.property,f.val,f.property,(cover C T f).mp tf⟩

end YesMetaZFC.SetTheory.Pmax
