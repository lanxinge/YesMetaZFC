import YesMetaZFC.SetTheory.Ord.Code.Enumeration
import YesMetaZFC.SetTheory.Ord.Code.Parity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Separation.Definable
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # Jensen 层内的序数配对枚举

旧层中的有界初段证书逐行决定旧高度处的整张枚举。新层用定义集构造该图，
再以内部自然数归纳添上有限尾部。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def oc_er_body_m : Formula 1 7 :=
  .conj (kpair0_m (.bound 6) (.bound 0) (.bound 1))
    (.conj (KP.succ0_m (.bound 2) (.bound 0))
      (.conj (oc_ep_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)) (rd_entry0_m (.bound 0) (.bound 1) (.bound 5))))

private theorem oc_er_delta_l : oc_er_body_m.IsDelta0 :=
  .conj (kpair0_delta_l ..) (.conj (KP.succ0_delta_l ..) (.conj (oc_ep_delta_l ..) (rd_entry0_delta_l ..)))

private theorem oc_er_closed_l : oc_er_body_m.FreeClosed :=
  ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,KP.succ0_m_freeClosed _ _ rfl rfl,
    oc_ep_m_freeClosed _ _ _ _ rfl rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

theorem ja_prod_l (k : M.Models KP) {Y A B : M.Domain} (cl : Rd_closed_d Y) (aY : M.mem A Y) (bY : M.mem B Y) :
    ∃ X, M.mem X Y ∧ M.IsCartesianProduct (kp_pair_l k) X A B := by
  obtain_dep ⟨X,xY,hX⟩ := cl.exists_l k .prod aY bY aY
  exact ⟨X,xY,fun w => (hX w).trans
    ⟨fun ⟨x,y,hx,hy,tag⟩ => ⟨x,hx,y,hy,tag⟩,fun ⟨x,hx,y,hy,tag⟩ => ⟨x,y,hx,hy,tag⟩⟩⟩

/-- 层内的非零极限序数确定一个作为成员出现的初段。 -/
theorem ja_en_prefix_layer_l (Z : M.Models ZF) {ω A α Y ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y) (lim : M.IsLimitOrdinal ρ) (rY : M.mem ρ Y) :
    ∃ β B, M.mem β α ∧ M.mem B Y ∧ Ja_value_d A β B ∧ Ra_height_d ρ B := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨β,B,ob,_,hB,ht⟩ := ja_height_exists_l Z (A := A) hw lim
  have impossible (le : M.MemberSubset α β) : False :=
    KP.mem_irrefl_d k ρ ((ht ρ).mpr ⟨ja_value_mono_l K le hY hB ρ rY,lim.1⟩)
  have lt : M.mem β α := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
    · exact (impossible (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (impossible (ob.transitive α lt)).elim
  exact ⟨β,B,lt,ja_value_mem_l K lt hB hY,hB,ht⟩

/-- 旧高度处的图在下一层一次形成。 -/
private theorem ja_en_at_height_l (Z : M.Models ZF) {B C ρ : M.Domain}
    (ht : Ra_height_d ρ B) (oρ : M.IsOrdinal ρ) (bC : M.mem B C)
    (tb : M.TransitiveSet B) (tc : M.TransitiveSet C) (cb : Rd_closed_d B) (cc : Rd_closed_d C)
    (localGraph : ∀ i, M.mem i ρ → ∃ G, M.mem G B ∧ Oc_en_d (ZF.modelsKP Z) i G) :
    ∃ G, M.mem G C ∧ Oc_en_d (ZF.modelsKP Z) ρ G := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  by_cases ne : Nonempty {x // M.mem x B}
  · let N := rt_model_l B ne
    let φ : UnarySchema 0 := {code := closedₛ[ (rt_exists_closed_l _).mpr oc_er_closed_l ] rt_exists_m 6 oc_er_body_m}
    let η : Env N 0 := ⟨Fin.elim0,fun _ => Classical.choice ne⟩
    have sat (w : N.Domain) : φ.denote η w ↔
        ∃ i p n X U G : N.Domain, KPair_d M w.val i.val p.val ∧ M.SuccessorOf n.val i.val ∧
          Oc_ep_d n.val X.val U.val G.val ∧ Rd_entry_d i.val p.val G.val := by
      have read (v : Fin 6 → N.Domain) := rt_model_delta_l tb ne oc_er_delta_l (rt_push_d (η.push w) 6 v)
      have row (v : Fin 6 → N.Domain) : Formula.satisfies (rt_push_d (η.push w) 6 v) oc_er_body_m ↔
          KPair_d M w.val (v 0).val (v 1).val ∧ M.SuccessorOf (v 2).val (v 0).val ∧
            Oc_ep_d (v 2).val (v 3).val (v 4).val (v 5).val ∧ Rd_entry_d (v 0).val (v 1).val (v 5).val := by
        refine (read v).trans ?_
        simp only [oc_er_body_m,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,KP.succ0_sat_l Z.1,oc_ep_sat_l k,rd_entry0_sat_l Z.1]
        rfl
      simp only [φ,schema_read,rt_exists_sat_l]
      exact ⟨fun ⟨v,h⟩ => ⟨v 0,v 1,v 2,v 3,v 4,v 5,(row v).mp h⟩,
        fun ⟨i,p,n,X,U,G,h⟩ => ⟨fun j => [i,p,n,X,U,G].get j,(row _).mpr h⟩⟩
    obtain_dep ⟨T,tC,read⟩ := rt_definable_l k cc bC (tc B bC) tb ne φ η
    refine ⟨T,tC,fun w => (read w).trans ⟨?_,?_⟩⟩
    · rintro ⟨hw,yes⟩
      obtain_dep ⟨i,p,n,X,U,G,kw,sn,ep,ip⟩ := (sat ⟨w,hw⟩).mp yes
      obtain_dep ⟨_,a,b,kp,code⟩ := ((ep.sound_l Z).entry_l k i.val p.val).mp ip
      exact ⟨i.val,(ht i.val).mpr ⟨i.property,(oc_pair_types_l I Z code).2.2⟩,p.val,a,b,kw,kp,code⟩
    · rintro ⟨i,iρ,p,a,b,kw,kp,code⟩
      have iB := ((ht i).mp iρ).1
      have ty := oc_pair_types_l I Z code
      have co := oc_pair_coord_l Z code
      have aB := ((ht a).mp (ordinal_down_l k ty.1 oρ co.1 iρ)).1
      have bB := ((ht b).mp (ordinal_down_l k ty.2.1 oρ co.2 iρ)).1
      have pB := cb .opair a b a aB bB aB p (rd_opair_value_l Z.1 kp)
      have wB := cb .opair i p i iB pB iB w (rd_opair_value_l Z.1 kw)
      obtain_dep ⟨n,on,sn⟩ := KP.ordinal_successor_l k (oρ.mem iρ)
      have nB := rd_succ_closed_l k cb iB sn
      obtain_dep ⟨G,gB,hG⟩ := localGraph n ((ht n).mpr ⟨nB,on⟩)
      obtain_dep ⟨X,xB,hX⟩ := ja_prod_l k cb nB nB
      obtain_dep ⟨U,uB,hU⟩ := cb.exists_l k .range gB gB gB
      have cert := hG.complete_l Z on ((oc_grid_read_l Z.1 (KP.exists_pair k)).mpr hX) hU
      have row := (hG.entry_l k i p).mpr ⟨sn.predecessor_mem,a,b,kp,code⟩
      exact ⟨wB,(sat ⟨w,wB⟩).mpr ⟨⟨i,iB⟩,⟨p,pB⟩,⟨n,nB⟩,⟨X,xB⟩,⟨U,uB⟩,⟨G,gB⟩,kw,sn,cert,row⟩⟩
  · have empty i (hi : M.mem i B) := ne ⟨⟨i,hi⟩⟩
    exact ⟨B,bC,fun p => iff_of_false (empty p) (fun ⟨i,hi,_⟩ => empty i ((ht i).mp hi).1)⟩

/-- 添上一项不需要搜寻更高层，值的两个坐标都不超过所添的序数。 -/
private theorem ja_en_succ_l (Z : M.Models ZF) {Y δ t G : M.Domain}
    (cl : Rd_closed_d Y) (tr : M.TransitiveSet Y) (ot : M.IsOrdinal t) (st : M.SuccessorOf t δ)
    (tY : M.mem t Y) (gY : M.mem G Y) (hG : Oc_en_d (ZF.modelsKP Z) δ G) :
    ∃ F, M.mem F Y ∧ Oc_en_d (ZF.modelsKP Z) t F := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨H,hH,complete⟩ := oc_en_exists_l Z ot
  obtain_dep ⟨p,ip⟩ := complete δ st.predecessor_mem
  obtain_dep ⟨_,a,b,kp,code⟩ := (hH.entry_l k δ p).mp ip
  have ty := oc_pair_types_l I Z code
  have co := oc_pair_coord_l Z code
  have aY := tr t tY a (ordinal_down_l k ty.1 ot co.1 st.predecessor_mem)
  have bY := tr t tY b (ordinal_down_l k ty.2.1 ot co.2 st.predecessor_mem)
  have δY := tr t tY δ st.predecessor_mem
  have pY := cl .opair a b a aY bY aY p (rd_opair_value_l Z.1 kp)
  obtain_dep ⟨w,kw⟩ := I.total δ p
  have wY := cl .opair δ p δ δY pY δY w (rd_opair_value_l Z.1 kw)
  obtain_dep ⟨F,fY,ins⟩ := rd_insert_closed_l k cl gY wY
  refine ⟨F,fY,fun q => (ins q).trans ⟨?_,?_⟩⟩
  · intro h
    rcases h with h | rfl
    · obtain_dep ⟨i,hi,p,a,b,tag,key,ix⟩ := (hG q).mp h
      exact ⟨i,ot.transitive δ st.predecessor_mem i hi,p,a,b,tag,key,ix⟩
    · exact ⟨δ,st.predecessor_mem,p,a,b,kw,kp,code⟩
  · rintro ⟨i,it,q',a',b',tag,key,ix⟩
    rcases (st i).mp it with lt | eq
    · exact .inl ((hG q).mpr ⟨i,lt,q',a',b',tag,key,ix⟩)
    · have e := Z.1.eq_of_same_members i δ eq
      subst i
      obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ix code
      have e := kpair_unique_l M Z.1 key kp
      subst q'
      exact .inr (kpair_unique_l M Z.1 tag kw)

variable (k : M.Models KP) in
private set_predicate Ra_en_tail_d / ra_en_tail_m (ρ Y n) in M using k,k.1,(kp_pair_l k) :=
  ⟪∀ δ ∈ Y, Formula.satisfies_isOrdinalAddition_iff(δ,ρ,n) → ∃ G ∈ Y, Oc_en_d(δ,G)⟫

private theorem ja_en_tail_l (Z : M.Models ZF) {ω ρ Y n δ G : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet Y) (cl : Rd_closed_d Y) (oρ : M.IsOrdinal ρ)
    (gY : M.mem G Y) (hG : Oc_en_d (ZF.modelsKP Z) ρ G)
    (nw : M.mem n ω) (δY : M.mem δ Y) (add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) δ ρ n) :
    ∃ F, M.mem F Y ∧ Oc_en_d (ZF.modelsKP Z) δ F := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 2 := {code := closedₛ ra_en_tail_m (.bound 1) (.bound 2) .newest}
  let η : Env M 2 := ⟨Fin.cases ρ (fun _ => Y),fun _ => Y⟩
  have sat m : φ.denote η m ↔ ∀ t, M.mem t Y → M.IsOrdinalAddition I t ρ m →
      ∃ F, M.mem F Y ∧ Oc_en_d k t F := readₛ ra_en_tail_sat_l k ..
  have all := hw.induction (fun m => φ.denote η m) (ZF.separation_exists_d Z φ η ω) (by
    intro e empty
    apply (sat e).mpr
    intro t _ add
    have eq := (ZF.ordinalAddition_zero_iff Z I empty).mp add
    exact ⟨G,gY,eq.symm ▸ hG⟩) (by
      intro m mw ih v mv
      apply (sat v).mpr
      intro t tY add
      obtain_dep ⟨d,hd,st⟩ := (ZF.ordinalAddition_successor_iff Z I ((hw.isOrdinal k).mem mw) mv).mp add
      obtain_dep ⟨F,fY,hF⟩ := (sat m).mp ih d (tr t tY d st.predecessor_mem) hd
      exact ja_en_succ_l Z cl tr (KP.successor_isOrdinal k (ZF.ordinalAddition_isOrdinal Z I oρ ((hw.isOrdinal k).mem mw) hd) st)
        st tY fY hF)
  exact (sat n).mp (all n nw) δ δY add

variable (k : M.Models KP) in
private set_predicate Ra_en_local_d / ra_en_local_m (A α) in M using k :=
  ⟪KP.ord0_sat_l(α) → ∀ Y, Ja_value_d(A,α,Y) → ∀ δ ∈ Y, KP.ord0_sat_l(δ) →
    ∃ G ∈ Y, Oc_en_d(δ,G)⟫

/-- 每段低于原层序数高度的规范逆配对图本身就在这一层中。 -/
theorem ja_en_local_l (Z : M.Models ZF) {ω A α Y δ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y) (δY : M.mem δ Y) (od : M.IsOrdinal δ) :
    ∃ G, M.mem G Y ∧ Oc_en_d (ZF.modelsKP Z) δ G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let φ : UnarySchema 1 := {code := closedₛ ra_en_local_m (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have sat a : φ.denote η a ↔ M.IsOrdinal a → ∀ V, Ja_value_d A a V →
      ∀ t, M.mem t V → M.IsOrdinal t → ∃ G, M.mem G V ∧ Oc_en_d k t G := readₛ ra_en_local_sat_l k ..
  apply (sat α).mp (ZF.mem_ind_l M Z I φ η ?_ α) oa Y hY δ δY od
  intro a ih
  apply (sat a).mpr
  intro oa V hV t tV ot
  obtain_dep ⟨b,ba,B,hB,C,step,tC⟩ := (ja_value_equation_l K hV t).mp tV
  have ob := oa.mem ba
  have keep x (hx : M.mem x C) := (ja_value_equation_l K hV x).mpr ⟨b,ba,B,hB,C,step,hx⟩
  have bC := (ja_step_spec_l K step).2.2
  have cb := (ja_value_closed_l K ob hB).1
  have cc := (ja_step_spec_l K step).1.1
  have tb := ja_value_trans_l K hB
  have tc := ja_step_trans_l K tb step
  obtain_dep ⟨ρ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
  have oρ := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) ob mul
  have ht := ja_height_l Z hw ob mul hB
  have lower i (iρ : M.mem i ρ) := (sat b).mp (ih b ba) ob B hB i ((ht i).mp iρ).1 (oρ.mem iρ)
  obtain_dep ⟨c,oc,sc⟩ := KP.ordinal_successor_l k ob
  obtain_dep ⟨U,hU⟩ := ja_value_exists_l K A c
  have eq := ja_step_unique_l K (ja_successor_l K ob sc hB hU) step
  obtain_dep ⟨τ,sum,_⟩ := ZF.ordinalAddition_existsUnique Z I ρ (hw.isOrdinal k)
  have prod := (ZF.ordinalMultiplication_successor_iff Z I (hw.isOrdinal k) ob sc).mpr ⟨ρ,mul,sum⟩
  have tτ := (ja_height_l Z hw oc prod (eq ▸ hU) t).mpr ⟨tC,ot⟩
  rcases (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal k) sum).mp tτ with tr' | ⟨n,nw,add⟩
  · obtain_dep ⟨G,hG,code⟩ := lower t tr'
    exact ⟨G,keep G ((ja_step_spec_l K step).2.1 G hG),code⟩
  · obtain_dep ⟨G,gC,code⟩ := ja_en_at_height_l Z ht oρ bC tb tc cb cc lower
    obtain_dep ⟨F,fC,cert⟩ := ja_en_tail_l Z hw tc cc oρ gC code nw tC add
    exact ⟨F,keep F fC,cert⟩

structure Ra_en_square_d (k : M.Models KP) (Y ρ G : M.Domain) : Prop where
  inside : M.mem G Y
  rows : Oc_en_d k ρ G
  square : let I := kp_pair_l k
    (∃ X, M.mem X Y ∧ M.IsCartesianProduct I X ρ ρ ∧ M.IsSetBijectionFromTo I G ρ X) ∨
    ∃ t X, M.mem t ρ ∧ M.mem X Y ∧ M.IsCartesianProduct I X t t ∧ M.IsSetInjectionFromTo I G ρ X

/-- 若第 ρ 项的最大坐标为 ρ，枚举图的值域是完整方块；
    若最大坐标更小，枚举图将 ρ 单射进严格较小的方块。 -/
theorem ja_en_square_cases_l (Z : M.Models ZF) {ω A α Y ρ : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y) (lim : M.IsLimitOrdinal ρ) (rY : M.mem ρ Y) :
    ∃ G, Ra_en_square_d (ZF.modelsKP Z) Y ρ G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hY
  have cl := (ja_value_closed_l K oa hY).1
  obtain_dep ⟨G,gY,hG⟩ := ja_en_local_l Z hw oa hY rY lim.1
  obtain_dep ⟨σ,oσ,sσ⟩ := KP.ordinal_successor_l k lim.1
  obtain_dep ⟨H,hH,all⟩ := oc_en_exists_l Z oσ
  obtain_dep ⟨q,rq⟩ := all ρ sσ.predecessor_mem
  obtain_dep ⟨_,a,b,kq,hq⟩ := (hH.entry_l k ρ q).mp rq
  have co := oc_pair_coord_l Z hq
  have ty := oc_pair_types_l I Z hq
  have aσ := ordinal_down_l k ty.1 oσ co.1 sσ.predecessor_mem
  have bσ := ordinal_down_l k ty.2.1 oσ co.2 sσ.predecessor_mem
  obtain_dep ⟨m,hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 oσ aσ bσ
  have mσ := hm.mem aσ bσ
  have om := oσ.mem mσ
  -- 已枚举各项的最大坐标不超过第 ρ 项的最大坐标。
  have coord i p (ip : Rd_entry_d i p G) : ∃ x y, KPair_d M p x y ∧ (M.mem x m ∨ x = m) ∧ (M.mem y m ∨ y = m) := by
    obtain_dep ⟨hi,x,y,kp,code⟩ := (hG.entry_l k i p).mp ip
    obtain_dep ⟨x',y',a',b',n,m',kp',kq',hn,hm',lt⟩ := (oc_pair_order_l Z kp kq code hq).mp hi
    obtain ⟨ex,ey⟩ := kpair_injective_l M kp' kp
    obtain ⟨ea,eb⟩ := kpair_injective_l M kq' kq
    subst x' y' a' b'
    have hmax : M.IsOrdinalMaximum a b m' := hm'
    have eq : m' = m := by
      rcases hmax with ⟨e,ba⟩ | ⟨e,ab⟩ <;> rcases hm with ⟨f,ba'⟩ | ⟨f,ab'⟩
      · exact e.trans f.symm
      · exact (ba.elim (fun h => KP.mem_irrefl_d k a (h ▸ ab'))
          (fun h => KP.mem_irrefl_d k a ((oσ.mem aσ).transitive b h a ab'))).elim
      · exact (ba'.elim (fun h => KP.mem_irrefl_d k a (h ▸ ab))
          (fun h => KP.mem_irrefl_d k a ((oσ.mem aσ).transitive b h a ab))).elim
      · exact e.trans f.symm
    subst m'
    have sub z (hz : M.mem z n ∨ z = n) : M.mem z m ∨ z = m :=
      lt.elim (fun nm => .inl (hz.elim (om.transitive n nm z) (fun e => e.symm ▸ nm)))
        (fun e => e.1 ▸ hz)
    exact ⟨x,y,kp,sub x hn.left_mem_or_eq,sub y hn.right_mem_or_eq⟩
  refine ⟨G,gY,hG,?_⟩
  rcases (sσ m).mp mσ with mr | eq
  · obtain_dep ⟨t,_,mt⟩ := KP.ordinal_successor_l k om
    have lt := oc_succ_in_lim_l k lim mr mt
    obtain_dep ⟨X,xY,hX⟩ := ja_prod_l k cl (tr ρ rY t lt) (tr ρ rY t lt)
    have ins z (hz : M.mem z m ∨ z = m) : M.mem z t :=
      (mt z).mpr (hz.elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))
    exact .inr ⟨t,X,lt,xY,hX,hG.injection_l Z lim.1 fun i p ip => by
      obtain_dep ⟨x,y,kp,xm,ym⟩ := coord i p ip
      exact (hX p).mpr ⟨x,ins x xm,y,ins y ym,kp⟩⟩
  · have e := Z.1.eq_of_same_members m ρ eq
    subst m
    obtain_dep ⟨X,xY,hX⟩ := ja_prod_l k cl rY rY
    have inj := hG.injection_l Z lim.1 (U := X) fun i p ip => by
      obtain_dep ⟨hi,x,y,kp,code⟩ := (hG.entry_l k i p).mp ip
      have co := oc_pair_coord_l Z code
      have ty := oc_pair_types_l I Z code
      exact (hX p).mpr ⟨x,ordinal_down_l k ty.1 lim.1 co.1 hi,y,ordinal_down_l k ty.2.1 lim.1 co.2 hi,kp⟩
    refine .inl ⟨X,xY,hX,inj,fun p hp => ?_⟩
    obtain_dep ⟨x,xr,y,yr,kp⟩ := (hX p).mp hp
    obtain_dep ⟨i,code⟩ := oc_pair_exists_l I Z (lim.1.mem xr) (lim.1.mem yr)
    obtain_dep ⟨n,hn⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 lim.1 xr yr
    have lt := (oc_pair_order_l Z kp kq code hq).mpr ⟨x,y,a,b,n,ρ,kp,kq,hn,hm,.inl (hn.mem xr yr)⟩
    exact ⟨i,lt,(hG.entry_l k i p).mpr ⟨lt,x,y,kp,code⟩⟩

end YesMetaZFC.SetTheory.InnerModel
