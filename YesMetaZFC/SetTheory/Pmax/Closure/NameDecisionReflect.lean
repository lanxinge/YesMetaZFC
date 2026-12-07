import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisionCodes
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover

/-! # 决定实码在实际准备行的 HC 读取 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_name_index_d / co_name_index_m (ω f g L J) in M using K, K.1 :=
  ⟪omega0_sat_l(ω) ∧ Oc_square_d(ω,L,ω,J) ∧ Fn0_d(ω,ω,f) ∧ Fn0_d(ω,ω,g) ∧
    ∀ k ∈ ω, ∀ i ∈ ω, ∀ j ∈ ω, rd_entry0_sat_l(k,i,f) → rd_entry0_sat_l(k,j,g) →
      ∃ p ∈ L, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,k,J)⟫

private theorem co_name_index_delta_l {n} (ω f g L J : Term n) :
    (co_name_index_m ω f g L J).IsDelta0 := by
  refine .conj (omega0_delta_l _) (.conj (oc_square_delta_l ..)
    (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) ?_)))
  iterate 3 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))

private noncomputable def co_name_index_body_l : Formula 1 5 :=
  co_name_index_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

private theorem co_name_index_closed_l : co_name_index_body_l.FreeClosed :=
  co_name_index_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

private noncomputable def co_name_index_core_l : Kh_form_m 5 :=
  Kh_form_m.of_formula_l co_name_index_body_l co_name_index_closed_l

private noncomputable def co_name_index_form_l : Kh_form_m 0 :=
  .existsE (.existsE (.existsE (.existsE (.existsE co_name_index_core_l))))

private theorem co_name_index_form_sat_l (A : M.Domain) (P : M.Domain → Prop) :
    Kh_truth_d A P co_name_index_form_l Fin.elim0 ↔ ∃ w, P w ∧ ∃ f, P f ∧ ∃ g, P g ∧ ∃ L, P L ∧ ∃ J, P J ∧
      Kh_truth_d A P co_name_index_core_l (Fin.cases J (Fin.cases L (Fin.cases g (Fin.cases f (Fin.cases w Fin.elim0))))) :=
  Iff.rfl

private theorem kh_counted_trans_l {X ω : M.Domain} :
    ∀ x, Kh_counted_in_d X ω x → ∀ y, M.mem y x → Kh_counted_in_d X ω y :=
  fun _ h _ hy => h.transitive_l hy

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 由同一个 HC 初等性实例得到解码的三个规范参数。复用背景方块，避免另假设小模型能计数所有实数。 -/
theorem co_name_stage_index_l {ω Ω X H A A' f g : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hH : H_d I Ω H)
    (index : Kc_index_d I ω f g)
    (elem : ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Kh_counted_in_d X ω (v i)) →
      (Kh_truth_d A' (Kh_counted_in_d X ω) φ v ↔ Kh_truth_d A (Hmem_d I Ω) φ v)) :
    Kh_counted_in_d X ω ω ∧ Kh_counted_in_d X ω f ∧ Kh_counted_in_d X ω g := by
  obtain_dep ⟨L,J,prod,square⟩ := kc_natural_square_l Z hw
  have wH := ZF.h_ordinal_l I Z lim hH wΩ
  have trans : ∀ x, Hmem_d I Ω x → ∀ y, M.mem y x → Hmem_d I Ω y := fun x xH y yx =>
    (hH y).mp (ZF.h_transitive_l I Z hH x ((hH x).mpr xH) y yx)
  have nat : Omega0_d ω := (omega0_iff_l (ZF.models_kpi_l Z) hw).mpr rfl
  have cert : Co_name_index_d ω f g L J :=
    ⟨nat,square,index.fst,index.snd,fun k kw i iw j jw ki kj =>
      (square.codes_l Z i j k).mp ⟨((index.read k i j).mp ⟨ki,kj⟩).2.2,kw⟩⟩
  have lH := ZF.h_product_limit_l Z hw lim wΩ hH wH wH prod
  have jH := kq_function_hmem_l Z hw lim wΩ hH lH wH (fn0_function_l K square.2.2.2.1)
  have fH := kq_function_hmem_l Z hw lim wΩ hH wH wH (fn0_function_l K index.fst)
  have gH := kq_function_hmem_l Z hw lim wΩ hH wH wH (fn0_function_l K index.snd)
  have read {P : M.Domain → Prop} (tr : ∀ x, P x → ∀ y, M.mem y x → P y)
      (B w f g L J : M.Domain) (pw : P w) (pf : P f) (pg : P g) (pl : P L) (pj : P J) :
      Kh_truth_d B P co_name_index_core_l (Fin.cases J (Fin.cases L (Fin.cases g (Fin.cases f (Fin.cases w Fin.elim0))))) ↔
        Co_name_index_d w f g L J := by
    let v : Fin 5 → M.Domain := Fin.cases J (Fin.cases L (Fin.cases g (Fin.cases f (Fin.cases w Fin.elim0))))
    have own : ∀ i, P (v i) :=
      Fin.cases pj (Fin.cases pl (Fin.cases pg (Fin.cases pf (Fin.cases pw (fun i => Fin.elim0 i)))))
    exact (kh_delta0_truth_l Z.1 B tr co_name_index_body_l co_name_index_closed_l
      (co_name_index_delta_l ..) v own pw).trans (co_name_index_sat_l K (⟨v,fun _ => w⟩ : Env M 5) ..)
  have exist : Kh_truth_d A (Hmem_d I Ω) co_name_index_form_l Fin.elim0 := (co_name_index_form_sat_l ..).mpr
    ⟨ω,(hH ω).mp wH,f,(hH f).mp fH,g,(hH g).mp gH,L,(hH L).mp lH,J,(hH J).mp jH,
      (read trans A ω f g L J ((hH ω).mp wH) ((hH f).mp fH) ((hH g).mp gH)
        ((hH L).mp lH) ((hH J).mp jH)).mpr cert⟩
  obtain_dep ⟨w,pw,f',pf,g',pg,L',pl,J',pj,ok⟩ :=
    (co_name_index_form_sat_l ..).mp ((elem 0 co_name_index_form_l Fin.elim0 (fun i => Fin.elim0 i)).mpr exist)
  have new := (read kh_counted_trans_l A' w f' g' L' J' pw pf pg pl pj).mp ok
  obtain_dep ⟨nat',square',ff,fg,rule⟩ := new
  have weq := (omega0_iff_l (ZF.models_kpi_l Z) hw).mp nat'
  subst w
  have same k (kw : M.mem k ω) : ∃ i j, Rd_entry_d k i f' ∧ Rd_entry_d k i f ∧ Rd_entry_d k j g' ∧ Rd_entry_d k j g := by
    obtain_dep ⟨i,iw,ki⟩ := ff.2.1 k kw
    obtain_dep ⟨j,jw,kj⟩ := fg.2.1 k kw
    have code := ((square'.codes_l Z i j k).mpr (rule k kw i iw j jw ki kj)).1
    have v := (index.read k i j).mpr ⟨iw,jw,code⟩
    exact_pack ⟨i,j,ki,v.1,kj,v.2⟩
  have ef : f' = f := ff.ext_l Z.1 index.fst fun k kw => by
    obtain_dep ⟨i,_,ki,ki',_⟩ := same k kw
    exact ⟨i,ki,ki'⟩
  have eg : g' = g := fg.ext_l Z.1 index.snd fun k kw => by
    obtain_dep ⟨_,j,_,_,kj,kj'⟩ := same k kw
    exact ⟨j,kj,kj'⟩
  exact ⟨pw,ef ▸ pf,eg ▸ pg⟩

/-- 决定的读取只使用同一 HC 内的坍塌证书。 -/
noncomputable def Co_name_stage_bit_d (P : M.Domain → Prop) (A ω z f g p α i : M.Domain) : Prop :=
  ∃ b, P b ∧ M.mem b A ∧ ∃ r, P r ∧ ∃ x, P x ∧ ∃ D, P D ∧ ∃ T, P T ∧ ∃ F, P F ∧
    KPair_d M r α i ∧ KPair_d M x p r ∧ Kc_iso_d ω z f g b D T F x

private noncomputable def co_name_label_body_l : Formula 1 13 :=
  .conj (kpair0_m (.bound 4) (.bound 11) (.bound 12))
    (.conj (kpair0_m (.bound 3) (.bound 10) (.bound 4))
      (kc_iso_m (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 5) (.bound 2) (.bound 1) .newest (.bound 3)))

private theorem co_name_label_closed_l : co_name_label_body_l.FreeClosed :=
  ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    kc_iso_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

noncomputable def co_name_stage_form_l : Kh_form_m 7 :=
  .existsE (.conj (.holds 0) (.existsE (.existsE (.existsE (.existsE (.existsE
    (Kh_form_m.of_formula_l co_name_label_body_l co_name_label_closed_l)))))))

theorem co_name_stage_bit_truth_l (ext : Extensional M) {P : M.Domain → Prop}
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (A ω z f g p α i : M.Domain)
    (own : ∀ a : Fin 7, P (([ω,z,f,g,p,α,i] : List M.Domain).get a)) :
    Kh_truth_d A P co_name_stage_form_l (fun j => [ω,z,f,g,p,α,i].get j) ↔
      Co_name_stage_bit_d P A ω z f g p α i := by
  have read b r x D T F (pb : P b) (pr : P r) (px : P x) (pd : P D) (pt : P T) (pf : P F) :
      let v := Fin.cases F (Fin.cases T (Fin.cases D (Fin.cases x (Fin.cases r
        (Fin.cases b (fun j : Fin 7 => [ω,z,f,g,p,α,i].get j))))))
      Kh_truth_d A P (Kh_form_m.of_formula_l co_name_label_body_l co_name_label_closed_l) v ↔
        KPair_d M r α i ∧ KPair_d M x p r ∧ Kc_iso_d ω z f g b D T F x := by
    dsimp only
    have h := kh_delta0_truth_l ext A tr co_name_label_body_l co_name_label_closed_l
      (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (kc_iso_delta_l ..)))
      (Fin.cases F (Fin.cases T (Fin.cases D (Fin.cases x (Fin.cases r (Fin.cases b (fun j : Fin 7 =>
        [ω,z,f,g,p,α,i].get j)))))))
      (Fin.cases pf (Fin.cases pt (Fin.cases pd (Fin.cases px (Fin.cases pr (Fin.cases pb own)))))) pb
    exact h.trans ((Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l ext ..)
      ((Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l ext ..) (kc_iso_sat_l ext ..)))))
  exact ⟨fun ⟨b,pb,bA,r,pr,x,px,D,pD,T,pT,F,pF,h⟩ =>
      ⟨b,pb,bA,r,pr,x,px,D,pD,T,pT,F,pF,(read b r x D T F pb pr px pD pT pF).mp h⟩,
    fun ⟨b,pb,bA,r,pr,x,px,D,pD,T,pT,F,pF,h⟩ =>
      ⟨b,pb,bA,r,pr,x,px,D,pD,T,pT,F,pF,(read b r x D T F pb pr px pD pT pF).mpr h⟩⟩

/-- 母背景的 HC 正好包含解码证书，实码本身由自然数上的函数界控制。 -/
theorem co_name_ground_label_l {ω Ω H A B z f g p α i : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hH : H_d I Ω H)
    (baire : Baire_d I ω B) (sub : M.MemberSubset A B) :
    Co_name_stage_bit_d (Hmem_d I Ω) A ω z f g p α i ↔
      ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α i := by
  constructor
  · rintro ⟨b,_,bA,r,hr,x,hx,D,hD,T,hT,F,hF,body⟩
    exact_pack ⟨b,bA,r,(hH r).mpr hr,x,(hH x).mpr hx,D,(hH D).mpr hD,T,(hH T).mpr hT,F,(hH F).mpr hF,body⟩
  · rintro ⟨b,bA,r,hr,x,hx,D,hD,T,hT,F,hF,body⟩
    have wH := ZF.h_ordinal_l I Z lim hH wΩ
    have fb := (baire.2 b).mp (sub b bA)
    have hb := (hH b).mp (kq_function_hmem_l Z hw lim wΩ hH wH wH fb)
    exact_pack ⟨b,hb,bA,r,(hH r).mp hr,x,(hH x).mp hx,D,(hH D).mp hD,T,(hH T).mp hT,F,(hH F).mp hF,body⟩

/-- 准备后的任一可数迭代行逐个读回带自然数标签的真实关系码。 -/
theorem co_name_stage_label_l {ω Ω X H A A' B z f g : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (baire : Baire_d I ω B) (sub : M.MemberSubset A B)
    (zw : M.mem z ω)
    (index : Kc_index_d I ω f g)
    (elem : ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ i, Kh_counted_in_d X ω (v i)) →
      (Kh_truth_d A' (Kh_counted_in_d X ω) φ v ↔ Kh_truth_d A (Hmem_d I Ω) φ v)) :
    ∀ p α i, Kh_counted_in_d X ω p → Kh_counted_in_d X ω α → M.mem i ω →
      (Co_name_stage_bit_d (Kh_counted_in_d X ω) A' ω z f g p α i ↔
        ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α i) := by
  obtain_dep ⟨ww,wf,wg⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem
  have wz := ww.transitive_l zw
  have hc {x : M.Domain} (h : Kh_counted_in_d X ω x) : Hmem_d I Ω x := by
    obtain_dep ⟨T,_,a,_,cover⟩ := h
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,a,cover⟩
  have tr : ∀ x, Hmem_d I Ω x → ∀ y, M.mem y x → Hmem_d I Ω y :=
    fun x xx y yx => (hH y).mp (ZF.h_transitive_l I Z hH x ((hH x).mpr xx) y yx)
  intro p α i pp pa iw
  let v : Fin 7 → M.Domain := fun j => [ω,z,f,g,p,α,i].get j
  have pv : ∀ j, Kh_counted_in_d X ω (v j) :=
    Fin.cases ww (Fin.cases wz (Fin.cases wf (Fin.cases wg
      (Fin.cases pp (Fin.cases pa (Fin.cases (ww.transitive_l iw) (fun j => Fin.elim0 j)))))))
  exact (co_name_stage_bit_truth_l Z.1 kh_counted_trans_l A' ω z f g p α i pv).symm.trans
    ((elem 7 co_name_stage_form_l v pv).trans
      ((co_name_stage_bit_truth_l Z.1 tr A ω z f g p α i (fun j => hc (pv j))).trans
        (co_name_ground_label_l Z hw lim wΩ hH baire sub)))

/-- 用一条原行内的全称公式运输整族自环；族本身可以超过该行的 HC。 -/
theorem co_name_order_family_move_l {ω z f g i c X R d Y S j T T' A A' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (wH : Kh_counted_in_d X ω ω) (zH : Kh_counted_in_d X ω z)
    (fH : Kh_counted_in_d X ω f) (gH : Kh_counted_in_d X ω g) (iH : Kh_counted_in_d X ω i)
    (wH' : Kh_counted_in_d Y ω ω) (zH' : Kh_counted_in_d Y ω z)
    (fH' : Kh_counted_in_d Y ω f) (gH' : Kh_counted_in_d Y ω g) (iH' : Kh_counted_in_d Y ω i)
    (tt : Rd_entry_d T T' j) (aa : Rd_entry_d A A' j) :
    (∀ p, M.mem p T → Kh_counted_in_d X ω p ∧ Co_name_stage_bit_d (Kh_counted_in_d X ω) A ω z f g p p i) ↔
    (∀ p, M.mem p T' → Kh_counted_in_d Y ω p ∧ Co_name_stage_bit_d (Kh_counted_in_d Y ω) A' ω z f g p p i) := by
  let terms : Fin 7 → Term 8 := fun k =>
    [Term.bound 3,Term.bound 4,Term.bound 5,Term.bound 6,Term.newest,Term.newest,Term.bound 7].get k
  let φ : Formula 1 7 := .forallMem .newest (.conj (kh_counted_m (.bound 3) .newest)
    (co_name_stage_form_l.native_l terms (.bound 3) (.bound 2)))
  have closed : φ.FreeClosed := by
    refine ⟨⟨rfl,rfl⟩,kh_counted_closed_l _ _ rfl rfl,co_name_stage_form_l.native_closed_l terms _ _ ?_ rfl rfl⟩
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))))
  let env {D b U B C : M.Domain} (sm : Smem_d I b D U) (hB : M.mem B D) (hC : M.mem C D)
      (hw : M.mem ω D) (hz : M.mem z D) (hf : M.mem f D) (hg : M.mem g D) (hi : M.mem i D) :
      Env (smdl_structure_l I (R := U) sm.1.2.1) 7 :=
    ⟨Fin.cases ⟨B,hB⟩ (Fin.cases ⟨C,hC⟩ (Fin.cases ⟨ω,hw⟩ (Fin.cases ⟨z,hz⟩
      (Fin.cases ⟨f,hf⟩ (Fin.cases ⟨g,hg⟩ (fun _ => ⟨i,hi⟩)))))),fun _ => ⟨ω,hw⟩⟩
  have read {D b U B C : M.Domain} (sm : Smem_d I b D U) (tr : M.TransitiveSet D)
      (hB : M.mem B D) (hC : M.mem C D) (hw : Kh_counted_in_d D ω ω)
      (hz : Kh_counted_in_d D ω z) (hf : Kh_counted_in_d D ω f) (hg : Kh_counted_in_d D ω g)
      (hi : Kh_counted_in_d D ω i) :
      Formula.satisfies (env sm hB hC (hw.mem_l tr) (hz.mem_l tr) (hf.mem_l tr) (hg.mem_l tr) (hi.mem_l tr)) φ ↔
        ∀ p, M.mem p B → Kh_counted_in_d D ω p ∧ Co_name_stage_bit_d (Kh_counted_in_d D ω) C ω z f g p p i := by
    let ρ := env sm hB hC (hw.mem_l tr) (hz.mem_l tr) (hf.mem_l tr) (hg.mem_l tr) (hi.mem_l tr)
    have test (p : (smdl_structure_l I (R := U) sm.1.2.1).Domain) :
        Formula.satisfies (ρ.push p) (.conj (kh_counted_m (.bound 3) .newest)
          (co_name_stage_form_l.native_l terms (.bound 3) (.bound 2))) ↔
          Kh_counted_in_d D ω p.val ∧ Co_name_stage_bit_d (Kh_counted_in_d D ω) C ω z f g p.val p.val i := by
      have value : (fun k => ((terms k).eval (ρ.push p)).val) =
          (fun k : Fin 7 => [ω,z,f,g,p.val,p.val,i].get k) :=
        funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))))))
      have h := co_name_stage_form_l.native_sat_l Z sm tr (ρ.push p) terms (.bound 3) (.bound 2)
      rw [value] at h
      exact (Formula.satisfies_conj_iff ..).trans ((and_congr
        (kh_counted_native_sat_l Z sm tr (ρ.push p) (.bound 3) .newest) h).trans
          (and_congr_right fun hp => co_name_stage_bit_truth_l Z.1 kh_counted_trans_l C ω z f g p.val p.val i
            (Fin.cases hw (Fin.cases hz (Fin.cases hf (Fin.cases hg
              (Fin.cases hp (Fin.cases hp (Fin.cases hi (fun k => k.elim0))))))))))
    change Formula.satisfies ρ φ ↔ _
    simp only [φ,Formula.satisfies_forallMem_iff,test]
    exact ⟨fun h p pB => h ⟨p,tr B hB p pB⟩ ((smem_member_l I sm.1 sm.2 _ ⟨B,hB⟩).mpr pB),
      fun h p pB => h p.val ((smem_member_l I sm.1 sm.2 p ⟨B,hB⟩).mp pB)⟩
  let hT := map.1.1.input_mem_of_pairMember tt
  let hA := map.1.1.input_mem_of_pairMember aa
  let hT' := map.1.1.output_mem_of_pairMember tt
  let hA' := map.1.1.output_mem_of_pairMember aa
  have fix {p} (hp : Kh_counted_in_d X ω p) := hp.fixed_l Z hw trX trY src dst map (wH.mem_l trX)
  let ρ := env src hT hA (wH.mem_l trX) (zH.mem_l trX) (fH.mem_l trX) (gH.mem_l trX) (iH.mem_l trX)
  let η := env dst hT' hA' (wH'.mem_l trY) (zH'.mem_l trY) (fH'.mem_l trY) (gH'.mem_l trY) (iH'.mem_l trY)
  have paired k : Rd_entry_d (ρ.bound k).val (η.bound k).val j :=
    Fin.cases tt (Fin.cases aa (Fin.cases (fix wH) (Fin.cases (fix zH)
      (Fin.cases (fix fH) (Fin.cases (fix gH) (fun _ => fix iH)))))) k
  have move := smap_source_l I Z hw src.1 dst.1 map φ closed ρ η paired
  exact (read src trX hT hA wH zH fH gH iH).symm.trans
    (move.trans (read dst trY hT' hA' wH' zH' fH' gH' iH'))

private noncomputable def co_name_chain_terms_l : Fin 7 → Term 11 := fun i =>
  [Term.bound 10,Term.bound 8,Term.bound 7,Term.bound 6,Term.newest,Term.bound 2,Term.bound 5].get i

private noncomputable def co_name_chain_bit_m : Formula 1 11 := .conj (kh_counted_m (.bound 10) (.bound 2))
  (.conj (kh_counted_m (.bound 10) .newest)
    (co_name_stage_form_l.native_l co_name_chain_terms_l (.bound 10) (.bound 9)))

private noncomputable def co_name_chain_schema_l : UnarySchema 8 := {
  code := closedₛ[by
    refine ⟨⟨rfl,rfl⟩,KP.succ0_m_freeClosed _ _ rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
    refine ⟨kh_counted_closed_l _ _ rfl rfl,kh_counted_closed_l _ _ rfl rfl,?_⟩
    exact co_name_stage_form_l.native_closed_l co_name_chain_terms_l (.bound 10) (.bound 9)
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))) rfl rfl] Formula.existsMem (.bound 2) (.conj (KP.succ0_m .newest (.bound 1))
    (.existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) co_name_chain_bit_m))) }

private noncomputable def co_name_chain_env_l {ω z f g o A C κ D c S : M.Domain}
    (sm : Smem_d I c D S)
    (wD : M.mem ω D) (zD : M.mem z D) (fD : M.mem f D) (gD : M.mem g D)
    (oD : M.mem o D) (aD : M.mem A D) (cD : M.mem C D) (kD : M.mem κ D) :
    Env (smdl_structure_l I (R := S) sm.1.2.1) 8 :=
  ⟨fun i => [⟨C,cD⟩,⟨κ,kD⟩,⟨o,oD⟩,⟨g,gD⟩,⟨f,fD⟩,⟨z,zD⟩,⟨A,aD⟩,⟨ω,wD⟩].get i,
    fun _ => ⟨ω,wD⟩⟩

private theorem co_name_chain_schema_read_l {ω z f g o A C κ D c S : M.Domain}
    (sm : Smem_d I c D S) (tr : M.TransitiveSet D)
    (wH : Kh_counted_in_d D ω ω) (zH : Kh_counted_in_d D ω z) (fH : Kh_counted_in_d D ω f)
    (gH : Kh_counted_in_d D ω g) (oH : Kh_counted_in_d D ω o)
    (aD : M.mem A D) (cD : M.mem C D) (kD : M.mem κ D) :
    let L := smdl_structure_l I (R := S) sm.1.2.1
    let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr)
      (gH.mem_l tr) (oH.mem_l tr) aD cD kD
    ∀ α : L.Domain, co_name_chain_schema_l.denote ρ α ↔
      ∃ β : L.Domain, M.mem β.val κ ∧ M.SuccessorOf β.val α.val ∧ ∃ p : L.Domain,
        Rd_entry_d β.val p.val C ∧ Kh_counted_in_d D ω α.val ∧ Kh_counted_in_d D ω p.val ∧
          Co_name_stage_bit_d (Kh_counted_in_d D ω) A ω z f g p.val α.val o := by
  dsimp only
  intro α
  let L := smdl_structure_l I (R := S) sm.1.2.1
  let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr)
    (gH.mem_l tr) (oH.mem_l tr) aD cD kD
  change co_name_chain_schema_l.denote ρ α ↔ _
  have succ (β : L.Domain) : Formula.satisfies ((ρ.push α).push β) (KP.succ0_m .newest (.bound 1)) ↔
      M.SuccessorOf β.val α.val :=
    (smem_delta_image_l I sm tr (KP.succ0_delta_l ..) _).trans (KP.succ0_sat_l Z.1 ..)
  have edge (β p : L.Domain) :
      Formula.satisfies (((ρ.push α).push β).push p) (rd_entry0_m (.bound 1) .newest (.bound 3)) ↔
        Rd_entry_d β.val p.val C :=
    (smem_delta_image_l I sm tr (rd_entry0_delta_l ..) _).trans (rd_entry0_sat_l Z.1 ..)
  have test (β p : L.Domain) :
      Formula.satisfies (((ρ.push α).push β).push p) co_name_chain_bit_m ↔
        Kh_counted_in_d D ω α.val ∧ Kh_counted_in_d D ω p.val ∧
          Co_name_stage_bit_d (Kh_counted_in_d D ω) A ω z f g p.val α.val o := by
    let η := ((ρ.push α).push β).push p
    have value : (fun j => ((co_name_chain_terms_l j).eval (((ρ.push α).push β).push p)).val) =
        (fun j : Fin 7 => [ω,z,f,g,p.val,α.val,o].get j) := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j =>
        Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.elim0 j) j) j) j) j) j) j) j <;> rfl
    have bits := co_name_stage_form_l.native_sat_l Z sm tr η co_name_chain_terms_l (.bound 10) (.bound 9)
    change (fun j => ((co_name_chain_terms_l j).eval η).val) = _ at value
    rw [value] at bits
    exact (Formula.satisfies_conj_iff ..).trans ((and_congr (kh_counted_native_sat_l Z sm tr η (.bound 10) (.bound 2))
      ((Formula.satisfies_conj_iff ..).trans (and_congr (kh_counted_native_sat_l Z sm tr η (.bound 10) .newest) bits))).trans
        (and_congr_right fun aH => and_congr_right fun pH =>
          co_name_stage_bit_truth_l Z.1 kh_counted_trans_l A ω z f g p.val α.val o
            (Fin.cases wH (Fin.cases zH (Fin.cases fH (Fin.cases gH (Fin.cases pH
              (Fin.cases aH (Fin.cases oH (fun i => Fin.elim0 i))))))))))
  unfold co_name_chain_schema_l
  apply (UnarySchema.read_open _ _ ρ α).trans
  simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff,succ,edge,test]
  exact exists_congr fun β => and_congr_left' (smem_member_l I sm.1 sm.2 β ⟨κ,kD⟩)

/-- 给定标签的决定集逐位读取该后继条件与实际标签证书。 -/
noncomputable def Co_name_chain_bits_d (D ω z f g o A C κ E : M.Domain) : Prop :=
  ∀ α, M.mem α E ↔ M.mem α κ ∧
    ∃ β, M.mem β κ ∧ M.SuccessorOf β α ∧ ∃ p, Rd_entry_d β p C ∧
      Kh_counted_in_d D ω α ∧ Kh_counted_in_d D ω p ∧
        Co_name_stage_bit_d (Kh_counted_in_d D ω) A ω z f g p α o

/-- 从同一实际模型中的运行图分离决定集。只使用该行自己的全分离。 -/
theorem co_name_chain_bits_l {ω z f g o A C κ D c S : M.Domain}
    (sm : Smem_d I c D S) (tr : M.TransitiveSet D)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) sm.1.2.1))
    (wH : Kh_counted_in_d D ω ω) (zH : Kh_counted_in_d D ω z) (fH : Kh_counted_in_d D ω f)
    (gH : Kh_counted_in_d D ω g) (oH : Kh_counted_in_d D ω o)
    (aD : M.mem A D) (cD : M.mem C D) (kD : M.mem κ D) :
    ∃ E, M.mem E D ∧ Co_name_chain_bits_d D ω z f g o A C κ E := by
  let L := smdl_structure_l I (R := S) sm.1.2.1
  let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr)
    (gH.mem_l tr) (oH.mem_l tr) aD cD kD
  have read := co_name_chain_schema_read_l Z sm tr wH zH fH gH oH aD cD kD
  obtain_dep ⟨E,hE⟩ := sep co_name_chain_schema_l ρ ⟨κ,kD⟩
  refine ⟨E.val,E.property,fun α => ⟨?_,?_⟩⟩
  · intro h
    let i : L.Domain := ⟨α,tr E.val E.property α h⟩
    obtain_dep ⟨ik,ok⟩ := (hE i).mp ((smem_member_l I sm.1 sm.2 i E).mpr h)
    obtain_dep ⟨β,bk,s,p,bp,bit⟩ := (read i).mp ok
    exact_pack ⟨(smem_member_l I sm.1 sm.2 i ⟨κ,kD⟩).mp ik,β.val,bk,s,p.val,bp,bit⟩
  · rintro ⟨ak,β,bk,s,p,bp,bit⟩
    let i : L.Domain := ⟨α,tr κ kD α ak⟩
    let j : L.Domain := ⟨β,tr κ kD β bk⟩
    let u : L.Domain := ⟨p,(rd_entry_transitive_l tr cD bp).2⟩
    exact (smem_member_l I sm.1 sm.2 i E).mp ((hE i).mpr
      ⟨(smem_member_l I sm.1 sm.2 i ⟨κ,kD⟩).mpr ak,(read i).mpr ⟨j,bk,s,u,bp,bit⟩⟩)

private noncomputable def co_name_bits_formula_l : Formula 1 9 :=
  .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 3))
    (pred_m co_name_chain_schema_l (fun i => .bound i.succ.succ) .newest)))

private theorem co_name_bits_closed_l : co_name_bits_formula_l.FreeClosed := by
  have h := pred_m_freeClosed co_name_chain_schema_l (fun i => Term.bound i.succ.succ) .newest (fun _ => rfl) rfl
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩

private theorem co_name_bits_formula_read_l {ω z f g o A C κ E D c S : M.Domain}
    (sm : Smem_d I c D S) (tr : M.TransitiveSet D)
    (wH : Kh_counted_in_d D ω ω) (zH : Kh_counted_in_d D ω z) (fH : Kh_counted_in_d D ω f)
    (gH : Kh_counted_in_d D ω g) (oH : Kh_counted_in_d D ω o)
    (aD : M.mem A D) (cD : M.mem C D) (kD : M.mem κ D) (eD : M.mem E D) :
    let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr)
      (gH.mem_l tr) (oH.mem_l tr) aD cD kD
    Formula.satisfies (ρ.push ⟨E,eD⟩) co_name_bits_formula_l ↔ Co_name_chain_bits_d D ω z f g o A C κ E := by
  dsimp only
  let L := smdl_structure_l I (R := S) sm.1.2.1
  let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr)
    (gH.mem_l tr) (oH.mem_l tr) aD cD kD
  let b : L.Domain := ⟨E,eD⟩
  let k : L.Domain := ⟨κ,kD⟩
  let body : Formula 1 10 := .iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 3))
    (pred_m co_name_chain_schema_l (fun i => .bound i.succ.succ) .newest))
  have mem := smem_member_l I sm.1 sm.2
  have test (i : L.Domain) :
      Formula.satisfies ((ρ.push b).push i) body ↔
        (M.mem i.val E ↔ M.mem i.val κ ∧ ∃ β, M.mem β κ ∧ M.SuccessorOf β i.val ∧
          ∃ p, Rd_entry_d β p C ∧ Kh_counted_in_d D ω i.val ∧ Kh_counted_in_d D ω p ∧
            Co_name_stage_bit_d (Kh_counted_in_d D ω) A ω z f g p i.val o) := by
    have eval : Formula.satisfies ((ρ.push b).push i)
        (pred_m co_name_chain_schema_l (fun x => .bound x.succ.succ) .newest) ↔
        co_name_chain_schema_l.denote ρ i := pred_sat_l ..
    simp only [body,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff]
    refine iff_congr (mem i b) (and_congr (mem i k) (eval.trans ?_))
    refine (co_name_chain_schema_read_l Z sm tr wH zH fH gH oH aD cD kD i).trans ⟨?_,?_⟩
    · rintro ⟨β,bk,s,p,bp,v⟩
      exact_pack ⟨β.val,bk,s,p.val,bp,v⟩
    · rintro ⟨β,bk,s,p,bp,v⟩
      exact_pack ⟨⟨β,tr κ kD β bk⟩,bk,s,⟨p,(rd_entry_transitive_l tr cD bp).2⟩,bp,v⟩
  change Formula.satisfies (ρ.push b) (.forallE body) ↔ _
  rw [Formula.satisfies_forall_iff]
  refine ⟨fun h α => ⟨fun aE => ?_,fun aκ => ?_⟩,fun h i => (test i).mpr (h i.val)⟩
  · let i : L.Domain := ⟨α,tr E eD α aE⟩
    exact ((test i).mp (h i)).mp aE
  · let i : L.Domain := ⟨α,tr κ kD α aκ.1⟩
    exact ((test i).mp (h i)).mpr aκ

/-- 运行、参数谓词和决定集沿同一实际初等箭头搬运，保留完整逐位判据。 -/
theorem co_name_chain_bits_move_l {ω z f g o D D' c S c' S' j A A' C C' κ κ' E E' : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (tr' : M.TransitiveSet D')
    (sm : Smem_d I c D S) (sm' : Smem_d I c' D' S') (map : Smap_d I ω c c' D D' j)
    (wH : Kh_counted_in_d D ω ω) (zH : Kh_counted_in_d D ω z) (fH : Kh_counted_in_d D ω f)
    (gH : Kh_counted_in_d D ω g) (oH : Kh_counted_in_d D ω o)
    (wH' : Kh_counted_in_d D' ω ω) (zH' : Kh_counted_in_d D' ω z) (fH' : Kh_counted_in_d D' ω f)
    (gH' : Kh_counted_in_d D' ω g) (oH' : Kh_counted_in_d D' ω o)
    (aa : Rd_entry_d A A' j) (cc : Rd_entry_d C C' j) (kk : Rd_entry_d κ κ' j) (ee : Rd_entry_d E E' j) :
    Co_name_chain_bits_d D ω z f g o A C κ E ↔ Co_name_chain_bits_d D' ω z f g o A' C' κ' E' := by
  have input {x y} (h : Rd_entry_d x y j) := map.1.1.input_mem_of_pairMember h
  have output {x y} (h : Rd_entry_d x y j) := map.1.1.output_mem_of_pairMember h
  have fix {x} (h : Kh_counted_in_d D ω x) := h.fixed_l Z hw tr tr' sm sm' map (wH.mem_l tr)
  let ρ := co_name_chain_env_l Z sm (wH.mem_l tr) (zH.mem_l tr) (fH.mem_l tr) (gH.mem_l tr)
    (oH.mem_l tr) (input aa) (input cc) (input kk)
  let η := co_name_chain_env_l Z sm' (wH'.mem_l tr') (zH'.mem_l tr') (fH'.mem_l tr') (gH'.mem_l tr')
    (oH'.mem_l tr') (output aa) (output cc) (output kk)
  have pair i : Rd_entry_d ((ρ.push ⟨E,input ee⟩).bound i).val ((η.push ⟨E',output ee⟩).bound i).val j :=
    Fin.cases ee (Fin.cases cc (Fin.cases kk (Fin.cases (fix oH) (Fin.cases (fix gH) (Fin.cases (fix fH)
      (Fin.cases (fix zH) (Fin.cases aa (Fin.cases (fix wH) (fun t => t.elim0))))))))) i
  have move := smap_source_l I Z hw sm.1 sm'.1 map co_name_bits_formula_l co_name_bits_closed_l
    (ρ.push ⟨E,input ee⟩) (η.push ⟨E',output ee⟩) pair
  exact (co_name_bits_formula_read_l Z sm tr wH zH fH gH oH (input aa) (input cc) (input kk) (input ee)).symm.trans
    (move.trans (co_name_bits_formula_read_l Z sm' tr' wH' zH' fH' gH' oH'
      (output aa) (output cc) (output kk) (output ee)))

end YesMetaZFC.SetTheory.Pmax
