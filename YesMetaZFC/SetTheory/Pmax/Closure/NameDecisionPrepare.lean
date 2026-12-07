import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisionStep
import YesMetaZFC.SetTheory.Pmax.Closure.DenseHeight

/-! # 原名的决定关系进入实际 Pmax 准备行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

/-- 原档案已逐行传递时，C3 的坍塌行与原行相同，并且参数迹沿原根腿运输。 -/
theorem Co_prepared_q_d.trans_stage_hc_l {ω Ω A z X p a x α T Q G H i d D R g : M.Domain}
    {v : Fin 29 → M.Domain}
    (P : Co_prepared_q_d CM ω Ω A z X p a x v)
    (hw : M.IsOmega ω) (bounded : ∀ t, M.mem t α → t = Ω ∨ M.mem t Ω)
    (hist : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T Q G H)
    (hi : M.mem i α) (id : Rd_entry_d i d Q) (trD : M.TransitiveSet D) (dst : Smem_d I d D R)
    (zg : It_map_d G z i g) :
    ∃ A', M.mem A' D ∧ Rd_entry_d P.A₀ A' g ∧ (∀ t, M.mem t A' ↔ M.mem t A ∧ M.mem t D) ∧
      ∀ n (φ : Kh_form_m n) (w : Fin n → M.Domain), (∀ j, Kh_counted_in_d D ω (w j)) →
        (Kh_truth_d A' (Kh_counted_in_d D ω) φ w ↔ Kh_truth_d A (Hmem_d I Ω) φ w) := by
  obtain_dep ⟨Y,b,S,f,A',tr,sm,em,leg,hAD,hAY,trace,truth⟩ :=
    P.stages α T Q G H i bounded hist.diagram hist.linear hist.first hist.steps hist.limits hi
  obtain_dep ⟨b₀,D₀,R₀,g₀,j,i₀,src,zg₀,bij,map,comp⟩ := leg
  have dEq := hist.diagram.model_function.2 i b₀ d i₀ id
  obtain_dep ⟨dD,dR⟩ := smdl_unique_l I (dEq ▸ src) dst.1
  subst b₀ D₀ R₀
  have read x y s t (xs : Rd_entry_d x s j) (yt : Rd_entry_d y t j) :
      M.mem x y ↔ M.mem s t := Smap_d.member_l I Z hw dst sm map xs yt
  obtain_dep ⟨incl,fix⟩ := mem_embedding_fixed_l Z trD bij.1 read tr
    (fun y hy => (bij.2 y hy).imp fun _ h => h.2)
  have eq : Y = D := Z.1.eq_of_same_members _ _ fun y => ⟨incl y,fun hy => by
    obtain_dep ⟨t,tY,yt⟩ := bij.1.1.2.2 y hy
    exact bij.1.2 y t t yt (fix t tY) ▸ tY⟩
  subst Y
  obtain_dep ⟨u,au,ua⟩ := (comp P.A₀ A').mp hAY
  have same := bij.1.1.1.2 _ _ _ ua (fix u (bij.1.1.input_mem_of_pairMember ua))
  have gg := hist.diagram.map_unique_l Z zg₀ zg
  exact ⟨A',hAD,gg ▸ same.symm ▸ au,trace,truth⟩

/-- 保存档案的末行读取 C3。根条件可换成已在同一载体与理想上构造的新参数条件。 -/
theorem Co_prepared_q_d.archive_stage_hc_l {ω Ω A z X p a x q s : M.Domain} {v : Fin 29 → M.Domain}
    (Q : Co_prepared_q_d CM ω Ω A z X p a x v)
    (P : Co_pmax_condition_d Z ω Ω z q) (S : Co_pmax_condition_d Z ω Ω z s)
    (sameD : P.D = Q.D) (sameJ : P.J.val = Q.J.val)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    {t : Fin 19 → M.Domain} (archive : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val s t) :
    M.TransitiveSet (t 12) ∧ Smem_d I (t 11) (t 12) (t 13) ∧
    Smap_d I ω Q.c (t 11) Q.D (t 12) (t 14) ∧ Rd_entry_d Q.k.val S.k.val (t 14) ∧
    ∃ A', Rd_entry_d Q.A₀ A' (t 14) ∧
      ∀ n (φ : Kh_form_m n) (w : Fin n → M.Domain), (∀ j, Kh_counted_in_d (t 12) ω (w j)) →
        (Kh_truth_d A' (Kh_counted_in_d (t 12) ω) φ w ↔ Kh_truth_d A (Hmem_d I Ω) φ w) := by
  obtain ⟨q₀,code⟩ := Q.code
  let P₀ := Q.condition_l CM (p := q₀) code
  have psrc : Smem_d I P.c Q.D P.R := sameD ▸ P.src
  have sameC := (smem_unique_l I Z.1 psrc Q.src).1
  have ph : Cl_upper_height_d Q.D ω P.k.val := sameD ▸ cl_condition_height_l Z P
  have sameK : P.k.val = Q.k.val := cl_upper_height_unique_l Z ph (cl_condition_height_l Z P₀)
  obtain_dep ⟨_,row⟩ := P.row_l Z wf hw
  obtain_dep ⟨_,_,_,_,h,last,tip,tr,sm,g,κg,_⟩ := cl_chain_archive_read_l Z hw P S row archive
  have kΩ := co_critical_countable_l Z hΩ S.transitive S.count (cl_condition_height_l Z S).2.2.1 S.k.property
  have bounded b (hb : M.mem b (t 1)) : b = Ω ∨ M.mem b Ω :=
    .inr (((last b).mp hb).elim (hΩ.1.transitive _ kΩ b) fun eq => (Z.1.eq_of_same_members b _ eq).symm ▸ kΩ)
  have native : Co_trans_history_d Z ω z Q.c Q.k.val Q.J.val (t 1) (t 2) (t 3) (t 4) (t 5) := by
    simpa only [sameC,sameK,sameJ] using h
  obtain_dep ⟨A',_,aa,_,elem⟩ := Q.trans_stage_hc_l CM hw bounded native last.predecessor_mem tip tr sm g
  exact_pack ⟨tr,sm,native.diagram.elementary _ _ _ _ _ _ _ _ _ g native.first tip Q.src.1 sm.1,
    sameK ▸ κg,A',aa,elem⟩

/-- 将同一 C3 证书应用到原根处的真实恒等历史。 -/
theorem Co_prepared_q_d.root_hc_l {ω Ω A z X p a x : M.Domain} {v : Fin 29 → M.Domain}
    (P : Co_prepared_q_d CM ω Ω A z X p a x v)
    (hw : M.IsOmega ω) (zΩ : M.mem z Ω) (zero : ∀ x, ¬ M.mem x z) :
    ∀ n (φ : Kh_form_m n) (w : Fin n → M.Domain), (∀ i, Kh_counted_in_d P.D ω (w i)) →
      (Kh_truth_d P.A₀ (Kh_counted_in_d P.D ω) φ w ↔ Kh_truth_d A (Hmem_d I Ω) φ w) := by
  obtain_dep ⟨o,α,T,Q,G,H,u,empty,len,diag,lin,first,steps,limits,leg,_,_,filters⟩ :=
    co_history_root_l Z hw P.src.1 P.k.property P.J.property
  have oz := Z.1.eq_of_same_members o z fun t => iff_of_false (empty t) (zero t)
  subst o
  have one i (hi : M.mem i α) : i = z :=
    ((len i).mp hi).elim (fun h => (zero i h).elim) (Z.1.eq_of_same_members i z)
  have hist : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T Q G H :=
    ⟨diag,lin,first,fun i hi => ⟨P.c,P.D,P.R,(one i hi).symm ▸ first,P.transitive,P.src⟩,
      steps,limits,fun _ _ h => (filters _ _ h).elim⟩
  obtain_dep ⟨A',_,_,trace,truth⟩ := P.trans_stage_hc_l CM hw (fun i hi => .inr ((one i hi).symm ▸ zΩ))
    hist len.predecessor_mem first P.transitive P.src leg
  have pars : A' = P.A₀ := Z.1.eq_of_same_members _ _ fun y => (trace y).trans (P.A_trace y).symm
  exact pars ▸ truth

/-- 由同一个原 L(ℝ) 偏序中的任意真实名字取得决定表，并在任意根以下准备逐位正确的条件。 -/
theorem co_pmax_name_prepare_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    {w k z₀ B R t : (N).Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (ew : w.val = ω) (ek : k.val = Ω) (ez : z₀.val = z) (ord : Co_pmax_poset_d W w k z₀ B R)
    (name : Name_d N B t) :
    ∃ V U A H o two f g, Co_name_tables_d W B R B t k V U ∧
      La_d K₀ A ∧ M.MemberSubset A B₀ ∧ H_d I Ω H ∧ M.SuccessorOf o z ∧ M.mem o ω ∧
      M.SuccessorOf two o ∧ M.mem two ω ∧ Kc_index_d I ω f g ∧
      (∀ p α, (Rd_entry_d p α V.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α o) ∧
        (Rd_entry_d p α U.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α z) ∧
        (Rd_entry_d p α R.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α two)) ∧
      ∀ p, (N).mem p B →
        ∃ (P : Co_pmax_condition_d Z ω Ω z p.val) (q a x : M.Domain) (v : Fin 29 → M.Domain)
          (Q : Co_prepared_q_d CM ω Ω A z P.D p.val a x v)
          (code : Rt_tuple_d (fun j : Fin 3 => [Q.D,Q.J.val,Q.a.val].get j) q),
          Co_pmax_lt_d Z P (Q.condition_l CM code) ∧
          (∀ p' α, Kh_counted_in_d Q.D ω p' → Kh_counted_in_d Q.D ω α →
            (Co_name_stage_bit_d (Kh_counted_in_d Q.D ω) Q.A₀ ω z f g p' α o ↔ Rd_entry_d p' α V.val) ∧
            (Co_name_stage_bit_d (Kh_counted_in_d Q.D ω) Q.A₀ ω z f g p' α z ↔ Rd_entry_d p' α U.val) ∧
            (Co_name_stage_bit_d (Kh_counted_in_d Q.D ω) Q.A₀ ω z f g p' α two ↔ Rd_entry_d p' α R.val)) ∧
          (∀ p' α, Kh_counted_in_d Q.D ω p' → M.mem α Q.k.val → Rd_entry_d p' p' R.val →
            ∃ r, Kh_counted_in_d Q.D ω r ∧ r ≠ p' ∧ Rd_entry_d r p' R.val ∧
              (Rd_entry_d r α V.val ∨ Rd_entry_d r α U.val) ∧
              ∃ D : Co_pmax_condition_d Z ω Ω z r, M.mem α D.k.val) ∧
          ∀ C, M.mem C Q.D → ∃ E, M.mem E Q.D ∧ ∀ α, M.mem α E ↔ M.mem α Q.k.val ∧
            ∃ β, M.mem β Q.k.val ∧ M.SuccessorOf β α ∧ ∃ p', Rd_entry_d β p' C ∧
              Kh_counted_in_d Q.D ω α ∧ Kh_counted_in_d Q.D ω p' ∧ Rd_entry_d p' α V.val := by
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  change e w = ω at ew
  change e k = Ω at ek
  change e z₀ = z at ez
  obtain_dep ⟨w',k',ew',ek',ow,_,agree⟩ := lr_hc_agreement_l Z hw hΩ
  have wEq : w' = w := Subtype.ext (ew'.trans ew.symm)
  have kEq : k' = k := Subtype.ext (ek'.trans ek.symm)
  subst w' k'
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  obtain_dep ⟨id,iw⟩ := ZF.exists_identityBijection Z I ω
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,iw.1⟩ hΩ
  obtain_dep ⟨H',hc⟩ := ZF.h_exists_l I Z reg.isCardinal
  have cover x (hx : Hmem_d I (e k) x) : ∃ a, e a = x := ((agree x).mp (ek ▸ hx)).imp fun _ h => h.1
  have empty a (az : (N).mem a z₀) : False := zero (e a) (ez ▸ (image_member_l e ei ef).mpr az)
  have absolute p : Nonempty (Co_pmax_condition_d W w k z₀ p) ↔
      Nonempty (Co_pmax_condition_d Z ω Ω z (e p)) := by
    have lift := (co_condition_absolute_l W e ei ef CM (p := p) wf ow (ew.symm ▸ hw)
      (ew.symm ▸ ek.symm ▸ hΩ) cover empty)
    simpa only [ew,ek,ez] using lift
  have outer p (pB : (N).mem p B) := (absolute p).mp ((ord.carrier p).mp pB)
  obtain_dep ⟨V,U,table⟩ := co_name_decisions_l W ord.order name
  have pHC p (pB : (N).mem p B) : Hmem_d I Ω (e p) := by
    obtain ⟨P⟩ := outer p pB
    exact (hc _).mp (co_condition_hc_l Z hw reg.isLimitOrdinal wΩ hc P)
  have aHC a (ak : (N).mem a k) : Hmem_d I Ω (e a) :=
    (hc _).mp (ZF.h_ordinal_l I Z reg.isLimitOrdinal hc (ek ▸ (image_member_l e ei ef).mpr ak))
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull {S : (N).Domain} {p α : M.Domain} (h : Rd_entry_d p α (e S)) :
      ∃ p' α', e p' = p ∧ e α' = α ∧ Rd_entry_d p' α' S := by
    obtain_dep ⟨b,tag,hb⟩ := h
    obtain ⟨b',hb',rfl⟩ := (ef S b).mp hb
    obtain_dep ⟨⟨p',rfl⟩,⟨α',rfl⟩⟩ := cl_pair_coordinates_l e ef tag
    exact ⟨p',α',rfl,rfl,(entry p' α' S).mpr ⟨e b',tag,(ef S _).mpr ⟨b',hb',rfl⟩⟩⟩
  have liftScope {S : (N).Domain}
      (bound : ∀ p α, Rd_entry_d p α S → Hmem_d I Ω (e p) ∧ Hmem_d I Ω (e α))
      {p α : M.Domain} (h : Rd_entry_d p α (e S)) : Hmem_d I Ω p ∧ Hmem_d I Ω α := by
    obtain_dep ⟨p',α',rfl,rfl,read⟩ := pull h
    exact bound p' α' read
  have side {S : (N).Domain} (bound : ∀ p α, Rd_entry_d p α S → (N).mem p B ∧ (N).mem α k) :
      ∀ p α, Rd_entry_d p α S → Hmem_d I Ω (e p) ∧ Hmem_d I Ω (e α) := fun p α edge =>
    let h := bound p α edge
    ⟨pHC p h.1,aHC α h.2⟩
  have orderBounds p q (edge : Rd_entry_d p q R) : Hmem_d I Ω (e p) ∧ Hmem_d I Ω (e q) := by
    obtain_dep ⟨pB,qB⟩ := ord.relation.2 p q edge
    exact ⟨pHC p pB,pHC q qB⟩
  obtain_dep ⟨A,H,z',o,two,f,g,la,sub,hH,empty',succ,ow',tsucc,tw,index,codes⟩ :=
    co_lr_name_real_codes_l Z wf hw hΩ reg.isLimitOrdinal wΩ baire tc (V := V) («W» := U) (R := R)
      (fun _ _ h => h.elim (liftScope (side table.yes_bound))
        (fun h => h.elim (liftScope (side table.no_bound)) (liftScope orderBounds)))
  have zeq := Z.1.eq_of_same_members z' z fun t => iff_of_false (empty' t) (zero t)
  subst z'
  have ambientStep p' α (aΩ : M.mem α Ω) (pp : Rd_entry_d p' p' R.val) :
      ∃ r, ∃ D : Co_pmax_condition_d Z ω Ω z r,
        M.mem r H ∧ r ≠ p' ∧ Rd_entry_d r p' R.val ∧
        (Rd_entry_d r α V.val ∨ Rd_entry_d r α U.val) ∧ M.mem α D.k.val := by
    obtain_dep ⟨b,b',rfl,eq,self⟩ := pull pp
    have be := ei eq
    subst b'
    have bB := (ord.relation.2 b b self).1
    let β : (N).Domain := ⟨α,lr_ordinal_l Z (hΩ.1.mem aΩ)⟩
    have βk : (N).mem β k := (image_member_l e ei ef).mp (ek.symm ▸ aΩ)
    have ne : b ≠ B := fun h => KP.mem_irrefl_d (ZF.modelsKP W) B (h ▸ bB)
    obtain_dep ⟨s,sb,dec⟩ := table.dense β βk b b (below_refl_l ord.order bB ne)
    obtain ⟨C⟩ := outer b bB
    obtain ⟨S⟩ := outer s sb.1
    have cΩ := co_critical_countable_l Z hΩ C.transitive C.count
      (cl_condition_height_l Z C).2.2.1 C.k.property
    obtain_dep ⟨δ,dΩ,ad,cd⟩ : ∃ δ, M.mem δ Ω ∧ (α = δ ∨ M.mem α δ) ∧ (C.k.val = δ ∨ M.mem C.k.val δ) := by
      rcases hΩ.1.wellOrder.linear.compare α aΩ C.k.val cΩ with eq | le | gt
      · exact ⟨C.k.val,cΩ,.inl (Z.1.eq_of_same_members _ _ eq),.inl rfl⟩
      · exact ⟨C.k.val,cΩ,.inr le,.inl rfl⟩
      · exact ⟨α,aΩ,.inl rfl,.inr gt⟩
    obtain_dep ⟨r,D,high,lt⟩ := co_prepared_height_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc S dΩ
    have rH : M.mem r H := co_condition_hc_l Z hw reg.isLimitOrdinal wΩ hH D
    obtain ⟨r₀,er⟩ := cover r (ek.symm ▸ (hH r).mp rH)
    subst r
    obtain ⟨D₀⟩ := (absolute r₀).mpr ⟨D⟩
    obtain ⟨S₀⟩ := (ord.carrier s).mp sb.1
    have rs : Co_pmax_lt_d W S₀ D₀ := by
      subst ω Ω z
      exact (co_strength_absolute_l W CM e ei ef wf ow hw empty S₀ D₀ S D).mpr lt
    have rB := (ord.carrier r₀).mpr ⟨D₀⟩
    have rs' := (ord.edges s r₀ S₀ D₀).mpr (.inr rs)
    have rb := ord.order.trans r₀ s b rB sb.1 bB rs' sb.2.2
    have low := table.lower β s r₀ ⟨rB,fun eq => KP.mem_irrefl_d (ZF.modelsKP W) B (eq ▸ rB),rs'⟩
    have oD := (cl_condition_height_l Z D).2.2.1
    have ltC := cd.elim (fun eq => eq.symm ▸ high) (oD.transitive δ high C.k.val)
    have distinct (eq : e r₀ = e b) : False := by
      have code' : Rt_tuple_d (fun j : Fin 3 => [D.D,D.J.val,D.a.val].get j) (e b) := eq ▸ D.code
      have same : C.D = D.D := congrFun (rt_tuple_inj_l C.code code') 0
      have oldHeight : Cl_upper_height_d D.D ω C.k.val := same ▸ cl_condition_height_l Z C
      have hh := cl_upper_height_unique_l Z oldHeight (cl_condition_height_l Z D)
      exact KP.mem_irrefl_d K D.k.val (hh ▸ ltC)
    exact_pack ⟨e r₀,D,rH,distinct,(entry ..).mp rb,
      dec.imp (fun h => (entry ..).mp (low.1 h)) (fun h => (entry ..).mp (low.2 h)),
      ad.elim (fun eq => eq.symm ▸ high) (oD.transitive δ high α)⟩
  refine_pack ⟨V,U,A,H,o,two,f,g,table,la,sub,hH,succ,ow',tsucc,tw,index,codes,?_⟩
  intro p hp
  obtain ⟨P⟩ := outer p hp
  obtain_dep ⟨q,a,x,v,Q,code,pq⟩ :=
    co_pmax_prepare_lr_l CM hw wf hΩ hΛ wΛ cof Λm meas baire tc la sub zero P
  have zw := (hw.isOrdinal K).transitive o ow' z succ.predecessor_mem
  have zΩ := hΩ.1.transitive ω wΩ z zw
  have elem := Q.root_hc_l CM hw zΩ zero
  have label := co_name_stage_label_l Z hw reg.isLimitOrdinal wΩ hΩ hH baire sub zw index elem
  have read p' α hp' hα :=
    And.intro ((label p' α o hp' hα ow').trans (codes p' α).1.symm)
      (And.intro ((label p' α z hp' hα zw).trans (codes p' α).2.1.symm)
        ((label p' α two hp' hα tw).trans (codes p' α).2.2.symm))
  refine_pack ⟨P,q,a,x,v,Q,code,pq,read,?_,?_⟩
  · intro p' α hp' aκ pp
    let D₀ := Q.condition_l CM code
    have hα := co_below_height_counted_l CM D₀ aκ
    have kΩ := co_critical_countable_l Z hΩ Q.transitive Q.count
      (cl_condition_height_l Z D₀).2.2.1 Q.k.property
    have aΩ := hΩ.1.transitive Q.k.val kΩ α aκ
    obtain_dep ⟨r,D,rH,ne,rp,rd,high⟩ := ambientStep p' α aΩ pp
    refine co_name_stage_step_l Z hw reg.isLimitOrdinal wΩ hΩ hH baire sub zw ow' tw index codes
      elem hp' hα D rH ne rp rd high ?_
    intro s edge
    obtain_dep ⟨s',p',rfl,rfl,sp⟩ := pull edge
    exact outer s' (ord.relation.2 s' p' sp).1
  intro C cD
  obtain_dep ⟨wh,fh,gh⟩ := co_name_stage_index_l Z hw reg.isLimitOrdinal wΩ hH index elem
  have oh := wh.transitive_l ow'
  obtain_dep ⟨E,ed,bits⟩ := co_name_chain_bits_l Z Q.src Q.transitive (Co_zf_core_d.separates_l Q.circle.core)
    wh (oh.transitive_l succ.predecessor_mem) fh gh oh Q.A_mem cD Q.k.property
  exact ⟨E,ed,fun α => (bits α).trans (and_congr_right fun _ =>
    exists_congr fun β => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun p' => and_congr_right fun _ => and_congr_right fun ah => and_congr_right fun ph =>
        (read p' α ph ah).1)⟩

end YesMetaZFC.SetTheory.Pmax
