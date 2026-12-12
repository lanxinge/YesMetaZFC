import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer
import YesMetaZFC.SetTheory.Ord.Code.FiniteTail

/-! # 限序数加上 ω 的层内单射

首段 ω 和新添的尾段分别用两个自然数标签配对。中间的序数逐点保留。
有限尾的证书全在以原序数为高度的初段内，因此整张图可在原层有界分离。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ra_tc_nat_d / ra_tc_nat_m (B E i n y) in M :=
  ⟪∃ p ∈ B, kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(y,p,E)⟫

private theorem ra_tc_nat_delta_l {d} (B E i n y : Term d) : (ra_tc_nat_m B E i n y).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_tc_rel_d / ra_tc_rel_m (B E ω θ z o x y) in M using k,k.1 :=
  ⟪(x ∈ θ ∧ x ∉ ω ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    (x ∈ ω ∧ Ra_tc_nat_d(B,E,z,x,y)) ∨
    (∃ n ∈ ω, ∃ l ∈ ω, ∃ F ∈ B, Oc_tail_d(B,θ,n,l,F,x) ∧ Ra_tc_nat_d(B,E,o,n,y))⟫

private theorem ra_tc_rel_delta_l {d} (B E ω θ z o x y : Term d) : (ra_tc_rel_m B E ω θ z o x y).IsDelta0 :=
  .disj (.conj (.mem ..) (.conj (.neg (.mem ..)) (.atom ..))) <|
    .disj (.conj (.mem ..) (ra_tc_nat_delta_l ..))
      (.existsMem _ (.existsMem _ (.existsMem _ (.conj (oc_tail_delta_l ..) (ra_tc_nat_delta_l ..)))))

/-- 当 θ 是非零极限序数，θ+ω 在包含它的 Jensen 层中可单射进 θ。 -/
theorem ja_tail_into_l (Z : M.Models ZF) {ω A α Y θ ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y) (lt : M.IsLimitOrdinal θ) (rY : M.mem ρ Y)
    (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) ρ θ ω) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hY
  have cl := (ja_value_closed_l K oa hY).1
  have lim := (ZF.ordinalAddition_isNormalOrdinalFunction Z I lt.1).limit_value (hw.isLimitOrdinal k) add
  have ωθ := ra_limit_omega_l Z hw lt
  obtain_dep ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨o,zo,one⟩ := hw.1.2 z zw
  have distinct : z ≠ o := fun e => zero z (e.symm ▸ zo.predecessor_mem)
  have θρ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
    (.inr ⟨z,zw,(ZF.ordinalAddition_zero_iff Z I zero).mpr rfl⟩)
  have θY := tr ρ rY θ θρ
  have ωρ x (hx : M.mem x ω) := lim.1.transitive θ θρ x (ωθ x hx)
  have ωY : M.mem ω Y := by
    rcases KP.ordinal_trichotomy_l k ow lt.1 with e | lt' | gt
    · exact e.symm ▸ θY
    · balance [tr θ]
    · exact (KP.mem_irrefl_d k θ (ωθ θ gt)).elim
  obtain_dep ⟨β,B,ltβ,bY,hB,ht⟩ := ja_en_prefix_layer_l Z hw oa hY lim rY
  have clB := (ja_value_closed_l K (oa.mem ltβ) hB).1
  have low x (hx : M.mem x ρ) := ((ht x).mp hx).1
  have nat x (hx : M.mem x ω) := low x (ωρ x hx)
  obtain_dep ⟨E,eY,hE⟩ := ja_en_local_l Z hw oa hY ωY ow
  have natCode {i n y} (iw : M.mem i ω) (nw : M.mem n ω) :
      Ra_tc_nat_d B E i n y ↔ M.mem y ω ∧ Oc_pair_d I i n y := by
    constructor
    · rintro ⟨p,_,kp,ep⟩
      obtain_dep ⟨yw,a,b,kt,code⟩ := (hE.entry_l k y p).mp ep
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M kt kp
      exact ⟨yw,code⟩
    · rintro ⟨yw,code⟩
      obtain_dep ⟨p,kp⟩ := I.total i n
      exact ⟨p,clB .opair i n i (nat i iw) (nat n nw) (nat i iw) p (rd_opair_value_l Z.1 kp),kp,
        (hE.entry_l k y p).mpr ⟨yw,i,n,kp,code⟩⟩
  have tail {x n} (xr : M.mem x ρ) (nw : M.mem n ω) :
      (∃ l, M.mem l ω ∧ ∃ F, M.mem F B ∧ Oc_tail_d B θ n l F x) ↔ M.IsOrdinalAddition I x θ n := by
    constructor
    · rintro ⟨l,_,F,_,cert⟩
      exact (cert.value_l Z hw).2.2
    · intro h
      obtain_dep ⟨l,F,cert⟩ := oc_tail_cert_l Z hw lim xr (.inr lt) nw h
      obtain_dep ⟨l',nl,l'w⟩ := hw.1.2 n nw
      have lw := Structure.SuccessorOf.eq Z.1 nl cert.2.2.1 ▸ l'w
      exact ⟨l,lw,F,rd_finite_seq_mem_l Z hw clB (nat n nw) lw
        (fn0_function_l k (cert.2.2.2.1.mono_target_l low)),cert.mono_l low⟩
  let P x y := (M.mem x θ ∧ ¬ M.mem x ω ∧ x = y) ∨
    (M.mem x ω ∧ M.mem y ω ∧ Oc_pair_d I z x y) ∨
    (∃ n, M.mem n ω ∧ M.IsOrdinalAddition I x θ n ∧ M.mem y ω ∧ Oc_pair_d I o n y)
  have relate {x y} (xr : M.mem x ρ) : Ra_tc_rel_d B E ω θ z o x y ↔ P x y := by
    refine or_congr Iff.rfl (or_congr (and_congr_right fun xw => natCode zw xw) ?_)
    apply exists_congr
    intro n
    apply and_congr_right
    intro nw
    refine ⟨fun ⟨l,lw,F,fB,cert,code⟩ => ⟨(tail xr nw).mp ⟨l,lw,F,fB,cert⟩,(natCode one nw).mp code⟩,?_⟩
    rintro ⟨a,code⟩
    obtain_dep ⟨l,lw,F,fB,cert⟩ := (tail xr nw).mpr a
    exact ⟨l,lw,F,fB,cert,(natCode one nw).mpr code⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (ra_tc_rel_m (.bound 6) (.bound 7) (.bound 5) (.bound 4) (.bound 8) (.bound 9) (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ra_tc_rel_delta_l ..))) }
  let η : Env M 7 := ⟨fun j => [ρ,θ,ω,B,E,z,o].get j,fun _ => ρ⟩
  -- 只在实际有序对域分离，读回精确的三种坐标关系。
  have params : ∀ i, M.mem (η.bound i) Y :=
    Fin.cases rY (Fin.cases θY (Fin.cases ωY (Fin.cases bY (Fin.cases eY
      (Fin.cases (tr ω ωY z zw) (Fin.cases (tr ω ωY o one) (fun j => j.elim0)))))))
  have sat q : φ.toUnarySchema.denote η q ↔ ∃ x, M.mem x ρ ∧ ∃ y, M.mem y θ ∧ KPair_d M q x y ∧ P x y := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,ra_tc_rel_sat_l k]
    exact exists_congr fun x => and_congr_right fun xr => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun _ => relate xr
  obtain_dep ⟨X,xY,hX⟩ := ja_prod_l k cl rY θY
  obtain_dep ⟨F,fY,hF⟩ := ja_separation_l Z oa hY xY φ η params
  have entry x y : Rd_entry_d x y F ↔ M.mem x ρ ∧ M.mem y θ ∧ P x y := by
    constructor
    · rintro ⟨q,kq,qF⟩
      obtain_dep ⟨a,ar,b,bθ,kp,rel⟩ := (sat q).mp ((hF q).mp qF).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M kq kp
      exact ⟨ar,bθ,rel⟩
    · rintro ⟨xr,yθ,h⟩
      obtain_dep ⟨q,kq⟩ := I.total x y
      exact ⟨q,kq,(hF q).mpr ⟨(hX q).mpr ⟨x,xr,y,yθ,kq⟩,(sat q).mpr ⟨x,xr,y,yθ,kq,h⟩⟩⟩
  have total x (xr : M.mem x ρ) : ∃ y, M.mem y θ ∧ Rd_entry_d x y F := by
    rcases (ZF.ordinalAddition_mem_iff Z I ow add).mp xr with old | ⟨n,nw,an⟩
    · by_cases xw : M.mem x ω
      · obtain_dep ⟨y,code⟩ := oc_pair_exists_l I Z (ow.mem zw) (ow.mem xw)
        have yw := oc_pair_natural_l I Z hw zw xw code
        exact ⟨y,ωθ y yw,(entry x y).mpr ⟨xr,ωθ y yw,.inr (.inl ⟨xw,yw,code⟩)⟩⟩
      · exact ⟨x,old,(entry x x).mpr ⟨xr,old,.inl ⟨old,xw,rfl⟩⟩⟩
    · obtain_dep ⟨y,code⟩ := oc_pair_exists_l I Z (ow.mem one) (ow.mem nw)
      have yw := oc_pair_natural_l I Z hw one nw code
      exact ⟨y,ωθ y yw,(entry x y).mpr ⟨xr,ωθ y yw,.inr (.inr ⟨n,nw,an,yw,code⟩)⟩⟩
  have disjoint {x n : M.Domain} (xθ : M.mem x θ) (nw : M.mem n ω) (a : M.IsOrdinalAddition I x θ n) : False :=
    (ZF.ordinalAddition_left_eq_or_mem Z I (ow.mem nw) a).elim
      (fun eq => KP.mem_irrefl_d k θ (eq ▸ xθ))
      (fun lt' => KP.mem_irrefl_d k θ (lt.1.transitive x xθ θ lt'))
  have fn {x y y'} (p : P x y) (q : P x y') : y = y' := by
    rcases p with ⟨xθ,xw,rfl⟩ | ⟨xw,_,h⟩ | ⟨n,nw,an,_,h⟩
    · exact q.elim (fun h => h.2.2) (fun h => h.elim (fun h => (xw h.1).elim)
        (fun ⟨_,nw,an,_⟩ => (disjoint xθ nw an).elim))
    · exact q.elim (fun h => (h.2.1 xw).elim) (fun q => q.elim
        (fun ⟨_,_,h'⟩ => oc_pair_unique_l I Z h h') (fun ⟨_,nw,an,_⟩ => (disjoint (ωθ x xw) nw an).elim))
    · rcases q with ⟨xθ,_,_⟩ | ⟨xw,_,_⟩ | ⟨m,mw,am,_,h'⟩
      · exact (disjoint xθ nw an).elim
      · exact (disjoint (ωθ x xw) nw an).elim
      · have eq := ZF.ordinalAddition_right_injective Z I lt.1 (ow.mem nw) (ow.mem mw) an am
        exact oc_pair_unique_l I Z (eq ▸ h) h'
  have inj {x x' y} (p : P x y) (q : P x' y) : x = x' := by
    rcases p with ⟨_,xw,rfl⟩ | ⟨_,yw,h⟩ | ⟨n,nw,an,yw,h⟩
    · exact q.elim (fun h => h.2.2.symm) (fun h => h.elim (fun h => (xw h.2.1).elim)
        (fun ⟨_,_,_,yw,_⟩ => (xw yw).elim))
    · exact q.elim (fun h => (h.2.1 (h.2.2.symm ▸ yw)).elim)
        (fun q => q.elim (fun ⟨_,_,h'⟩ => (oc_pair_injective_l I Z h h').2)
          (fun ⟨_,_,_,_,h'⟩ => (distinct (oc_pair_injective_l I Z h h').1).elim))
    · rcases q with ⟨_,xw,e⟩ | ⟨_,_,h'⟩ | ⟨m,_,am,_,h'⟩
      · exact (xw (e.symm ▸ yw)).elim
      · exact (distinct (oc_pair_injective_l I Z h' h).1).elim
      · have eq := (oc_pair_injective_l I Z h h').2
        obtain_dep ⟨t,_,unique⟩ := ZF.ordinalAddition_existsUnique Z I θ (ow.mem nw)
        exact (unique x an).trans (unique x' (eq.symm ▸ am)).symm
  have rel : M.IsSetRelation I F := fun q hq =>
    ((hX q).mp ((hF q).mp hq).1).elim fun x ⟨_,y,_,kq⟩ => ⟨x,y,kq⟩
  exact ⟨F,fY,⟨⟨⟨rel,fun x y z xy xz => fn ((entry x y).mp xy).2.2 ((entry x z).mp xz).2.2⟩,
    fun x => ⟨fun hx => (total x hx).imp (fun y h => h.2),fun ⟨y,h⟩ => ((entry x y).mp h).1⟩,total⟩,
    fun x y z xz yz => inj ((entry x z).mp xz).2.2 ((entry y z).mp yz).2.2⟩⟩

variable (k : M.Models KP) in
private set_predicate Ra_sq_into_d / ra_sq_into_m (Y ρ) in M using k,k.1,(kp_pair_l k) :=
  ⟪ρ ∈ Y → KP.limit0_sat_l(ρ) → ∃ X ∈ Y, ∃ F ∈ Y,
    Formula.satisfies_isCartesianProduct_iff(X,ρ,ρ) ∧ Formula.satisfies_isInjectionFromTo_iff(F,X,ρ)⟫

/-- 典范枚举覆盖全方块时反转它。否则先压到较小限序数；
    最后一个 ω 段由两个自然数标签吸收。 -/
theorem ja_square_into_l (Z : M.Models ZF) {ω A α Y ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y) (lim : M.IsLimitOrdinal ρ) (rY : M.mem ρ Y) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ X F, M.mem X Y ∧ M.mem F Y ∧ M.IsCartesianProduct I X ρ ρ ∧ M.IsSetInjectionFromTo I F X ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let ow := hw.isOrdinal k
  have tr := ja_value_trans_l K hY
  have cl := (ja_value_closed_l K oa hY).1
  let φ : UnarySchema 1 := {code := closedₛ ra_sq_into_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => Y,fun _ => Y⟩
  have sat r : φ.denote η r ↔ (M.mem r Y → M.IsLimitOrdinal r →
      ∃ X F, M.mem X Y ∧ M.mem F Y ∧ M.IsCartesianProduct I X r r ∧ M.IsSetInjectionFromTo I F X r) := by
    have ev : φ.denote η r ↔ Ra_sq_into_d k Y r := readₛ ra_sq_into_sat_l k ..
    exact ev.trans ⟨fun h ry lo => by
      obtain_dep ⟨X,xy,F,fy,hx,hf⟩ := h ry lo
      exact ⟨X,F,xy,fy,hx,hf⟩,fun h ry lo => by
      obtain_dep ⟨X,F,xy,fy,hx,hf⟩ := h ry lo
      exact ⟨X,xy,F,fy,hx,hf⟩⟩
  apply (sat ρ).mp (ZF.mem_ind_l M Z I φ η ?_ ρ) rY lim
  intro r ih
  apply (sat r).mpr
  intro ry lr
  obtain_dep ⟨G,g⟩ := ja_en_square_cases_l Z hw oa hY lr ry
  rcases g.square with ⟨X,xY,hX,bf⟩ | ⟨t,X,tr',xY,hX,tf⟩
  · obtain_dep ⟨F,fY,inv,_⟩ := ja_inverse_bij_l Z oa hY ry xY g.inside bf
    exact ⟨X,F,xY,fY,hX,inv.1⟩
  · -- t 的有限尾给出包含它的最小限界。
    obtain_dep ⟨b,n,l,F,tail⟩ := oc_tail_exists_l Z hw lr tr'
    obtain_dep ⟨nw,base,add⟩ := tail.value_l Z hw
    obtain_dep ⟨e,_,_,eb⟩ := tail.2.2.2.2.2.1
    have br := (tail.2.2.2.1.bound_l eb).2
    have ob := lr.1.mem br
    obtain_dep ⟨s,bs,_⟩ := ZF.ordinalAddition_existsUnique Z I b ow
    have ls := (ZF.ordinalAddition_isNormalOrdinalFunction Z I ob).limit_value (hw.isLimitOrdinal k) bs
    have ts := (ZF.ordinalAddition_mem_iff Z I ow bs).mpr (.inr ⟨n,nw,add⟩)
    have sub x (xs : M.mem x s) : M.mem x r := ((ZF.ordinalAddition_mem_iff Z I ow bs).mp xs).elim
      (lr.1.transitive b br x) (fun ⟨m,mw,am⟩ => ZF.oa_finite_bound_l Z I hw lr br mw am)
    have shrink : ∃ θ f, M.mem θ r ∧ M.IsLimitOrdinal θ ∧ M.mem f Y ∧ M.IsSetInjectionFromTo I f r θ := by
      rcases KP.ordinal_trichotomy_l k ls.1 lr.1 with eq | sr | rs
      · subst s
        rcases base with zero | bl
        · have er := ZF.ordinalAddition_empty_left Z I zero ω ow r bs
          have tw := er ▸ tr'
          obtain_dep ⟨i,code⟩ := oc_pair_exists_l I Z (ow.mem tw) (ow.mem tw)
          obtain_dep ⟨p,kp⟩ := I.total t t
          have ir := er.symm ▸ oc_pair_natural_l I Z hw tw tw code
          have ip := (g.rows.entry_l k i p).mpr ⟨ir,t,t,kp,code⟩
          obtain_dep ⟨a,at',c,_,kp'⟩ := (hX p).mp (tf.1.output_mem_of_pairMember ip)
          exact (KP.mem_irrefl_d k t ((kpair_injective_l M kp' kp).1 ▸ at')).elim
        · obtain_dep ⟨f,fY,hf⟩ := ja_tail_into_l Z hw oa hY bl ry bs
          exact ⟨b,f,br,bl,fY,hf⟩
      · have sy := tr r ry s sr
        obtain_dep ⟨U,H,uY,hY',hU,hH⟩ := (sat s).mp (ih s sr) sy ls
        have box p (hp : M.mem p X) : M.mem p U := by
          obtain_dep ⟨a,at',c,ct,kp⟩ := (hX p).mp hp
          exact (hU p).mpr ⟨a,ls.1.transitive t ts a at',c,ls.1.transitive t ts c ct,kp⟩
        obtain_dep ⟨f,fY,hf⟩ := ja_comp_inj_l Z oa hY ry uY sy g.inside hY'
          ⟨tf.1.mono_target_l I box,tf.2⟩ hH
        exact ⟨s,f,sr,ls,fY,hf⟩
      · exact (KP.mem_irrefl_d k r (sub r rs)).elim
    obtain_dep ⟨θ,f,θr,lθ,fY,hf⟩ := shrink
    have θY := tr r ry θ θr
    obtain_dep ⟨U,H,uY,hY',hU,hH⟩ := (sat θ).mp (ih θ θr) θY lθ
    obtain_dep ⟨V,vY,hV⟩ := ja_prod_l k cl ry ry
    obtain_dep ⟨L,lY,hl⟩ := ja_square_map_l Z oa hY ry θY vY uY fY hf hV hU
    obtain_dep ⟨J,jY,hJ⟩ := ja_comp_inj_l Z oa hY vY uY ry lY hY' hl
      ⟨hH.1.mono_target_l I (lr.1.transitive θ θr),hH.2⟩
    exact ⟨V,J,vY,jY,hV,hJ⟩

end YesMetaZFC.SetTheory.InnerModel
