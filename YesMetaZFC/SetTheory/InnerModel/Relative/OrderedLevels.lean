import YesMetaZFC.SetTheory.InnerModel.Relative.OrderedHierarchy
import YesMetaZFC.SetTheory.KP.Finite
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 相对 Jensen 宏层的有序微层识别 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Ja_order_access_d (s C x a : M.Domain) : Prop :=
  M.IsOrdinal a ∧ ∃ U R, M.mem U C ∧ M.mem x U ∧ Ja_order_value_d s a U R

private noncomputable def ja_order_access_s : S1_binary 2 where
  matrix := {
    code := closedₛ .conj (KP.ord0_m (.bound 1)) <|
      Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| .conj (.mem (.bound 3) (.bound 7)) <|
      .conj (.mem (.bound 6) (.bound 3)) <| .conj (kpair0_m (.bound 1) (.bound 3) (.bound 2))
        ((rc_value_s ja_order_op_s).matrix_m (fun _ => .bound 8) (.bound 5) (.bound 1) .newest)
    delta0 := deltaₛ .conj (KP.ord0_delta_l _) <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (.mem ..) <| .conj (.mem ..) <| .conj (kpair0_delta_l ..) ((rc_value_s ja_order_op_s).matrix.delta0.bind_l _) }

private theorem ja_order_access_sat_l (K : M.Models KP) {s C x a : M.Domain} :
    ja_order_access_s.schema.denote ⟨Fin.cases C (fun _ => s),fun _ => s⟩ x a ↔ Ja_order_access_d s C x a := by
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => s),fun _ => s⟩
  have mat B : ja_order_access_s.matrix.toUnarySchema.denote ((ρ.push x).push a) B ↔
      M.IsOrdinal a ∧ ∃ U, M.mem U B ∧ ∃ R, M.mem R B ∧ ∃ p, M.mem p B ∧ ∃ w, M.mem w B ∧
        M.mem U C ∧ M.mem x U ∧ KPair_d M p U R ∧
          (rc_value_s ja_order_op_s).matrix.toUnarySchema.denote (((ja_env_l s).push a).push p) w := by
    simp only [ja_order_access_s,schema_read,Formula.satisfies_conj_iff,KP.ord0_sat_l K,
      Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff,kpair0_sat_l K.1,S1_binary.matrix_sat_l]
    rfl
  rw [S1_binary.sat_l]
  constructor
  · rintro ⟨B,cert⟩
    obtain_dep ⟨ord,U,_,R,_,p,_,w,_,uC,xU,tag,rec⟩ := (mat B).mp cert
    exact_pack ⟨ord,U,R,uC,xU,p,(S1_binary.sat_l ..).mpr ⟨w,rec⟩,tag⟩
  · rintro ⟨ord,U,R,uC,xU,p,rec,tag⟩
    obtain_dep ⟨w,hw⟩ := (S1_binary.sat_l ..).mp rec
    obtain_dep ⟨B,b⟩ := kp_finite_cover_l K [U,R,p,w]
    exact ⟨B,(mat B).mpr ⟨ord,U,(b U (by simp)).2,R,(b R (by simp)).2,p,(b p (by simp)).2,
      w,(b w (by simp)).2,uC,xU,tag,hw⟩⟩

/-- 先以 Σ₁ 收集给每个成员保留一个出现层，再在共同序数界内截取全部可见层。
    可见载体自身也是集合成员，因此所取截口没有最后一层。 -/
private theorem ja_order_cut_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {s S O C : M.Domain} (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (kind : Rw_bound_d S O)
    (trC : M.TransitiveSet C) (ne : ∃ x, M.mem x C)
    (cover : ∀ x, M.mem x C → ∃ a, Ja_order_access_d s C x a) :
    ∃ a R, M.IsOrdinal a ∧ Ja_order_value_d s a C R := by
  let kp := (KPi.models_iff_l.mp K).1
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => s),fun _ => s⟩
  obtain_dep ⟨B,chosen⟩ := KP.s1_collection_l kp ja_order_access_s ρ C (fun x hx =>
    (cover x hx).imp fun a h => (ja_order_access_sat_l kp).mpr h)
  obtain_dep ⟨A,ha⟩ := KP.exists_pair kp B B
  obtain_dep ⟨θ,oθ,upper⟩ := KPi.ordinal_bound_l K A
  have bounds x (xc : M.mem x C) : ∃ a, M.mem a θ ∧ Ja_order_access_d s C x a := by
    obtain_dep ⟨a,aB,w,_,cert⟩ := chosen x xc
    have h : Ja_order_access_d s C x a := (ja_order_access_sat_l kp).mp ((S1_binary.sat_l ..).mpr ⟨w,cert⟩)
    exact ⟨a,upper B ((ha B).mpr (.inl rfl)) a aB h.1,h⟩
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (.existsE (ja_order_value_m (.bound 4) (.bound 2) (.bound 1) .newest)) }
  obtain_dep ⟨D,hd⟩ := sep φ ρ θ
  have cut a : M.mem a D ↔ M.mem a θ ∧ ∃ U R, M.mem U C ∧ Ja_order_value_d s a U R := by
    have sat : φ.denote ρ a ↔ ∃ U R, M.mem U C ∧ Ja_order_value_d s a U R := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,ja_order_value_sat_l kp.1]
      exact ⟨fun ⟨U,uC,R,h⟩ => ⟨U,R,uC,h⟩,fun ⟨U,R,uC,h⟩ => ⟨U,uC,R,h⟩⟩
    exact (hd a).trans (and_congr_right fun _ => sat)
  have td : M.TransitiveSet D := by
    intro a ad b ba
    obtain_dep ⟨aθ,U,R,uC,ord⟩ := (cut a).mp ad
    obtain_dep ⟨V,T,old⟩ := ja_order_value_exists_l K s b
    exact (cut b).mpr ⟨oθ.transitive a aθ b ba,V,T,
      trC U uC V (ja_order_mem_l K wf seed tr wo kind (oθ.mem aθ) ba old ord),old⟩
  have od := KP.ordinal_of_transitive_l kp td (fun a ad => oθ.mem ((cut a).mp ad).1)
  have nl : ∃ a, M.mem a D := by
    obtain_dep ⟨x,xc⟩ := ne
    obtain_dep ⟨a,aθ,_,U,R,uC,_,v⟩ := bounds x xc
    exact ⟨a,(cut a).mpr ⟨aθ,U,R,uC,v⟩⟩
  have ext a (ad : M.mem a D) : ∃ b, M.mem b D ∧ M.mem a b := by
    obtain_dep ⟨aθ,U,R,uC,u⟩ := (cut a).mp ad
    obtain_dep ⟨b,bθ,_,V,T,vC,uv,v⟩ := bounds U uC
    have bd := (cut b).mpr ⟨bθ,V,T,vC,v⟩
    rcases oθ.wellOrder.linear.compare a aθ b bθ with eq | ab | ba
    · have e := kp.1.eq_of_same_members a b eq
      subst b
      exact (KP.mem_irrefl_d kp U ((ja_order_value_unique_l K v u).1 ▸ uv)).elim
    · exact ⟨b,bd,ab⟩
    · exact (KP.mem_irrefl_d kp U ((ja_order_end_l K wf seed tr wo kind (oθ.mem aθ) ba v u).1 U uv)).elim
  obtain_dep ⟨V,R,v⟩ := ja_order_value_exists_l K s D
  have eq : V = C := kp.1.eq_of_same_members V C fun x => by
    rw [ja_order_limit_l K wf seed tr wo kind ⟨od,nl,ext⟩ v x]
    refine ⟨?_,fun xc => ?_⟩
    · rintro ⟨a,ad,U,T,u,xU⟩
      obtain_dep ⟨_,W,L,wC,w⟩ := (cut a).mp ad
      exact trC W wC x ((ja_order_value_unique_l K u w).1 ▸ xU)
    · obtain_dep ⟨a,aθ,_,W,L,wC,xW,w⟩ := bounds x xc
      exact_pack ⟨a,(cut a).mpr ⟨aθ,W,L,wC,w⟩,W,L,w,xW⟩
  exact ⟨D,R,od,eq ▸ v⟩

/-- 从一个已识别的微层取原 Jensen 宏后继。只在这个实际闭包上做分离。 -/
private theorem ja_order_hull_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {s S O a U R C : M.Domain} (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (kind : Rw_bound_d S O)
    (oa : M.IsOrdinal a) (u : Ja_order_value_d s a U R) (step : Jh_step_d U C) :
    ∃ b T, M.IsOrdinal b ∧ Ja_order_value_d s b C T := by
  let kp := (KPi.models_iff_l.mp K).1
  have old := ja_order_coherence_l K wf seed tr wo kind a oa u
  have closed := (jh_step_spec_l K step).1
  have trC := jh_step_transitive_l K old.1 step
  let φ : UnarySchema 2 := {code := .existsE ja_order_access_s.schema.code}
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => s),fun _ => s⟩
  obtain_dep ⟨D,hd⟩ := sep φ ρ C
  have test x : M.mem x D ↔ M.mem x C ∧ ∃ b, Ja_order_access_d s C x b := by
    apply (hd x).trans
    exact and_congr_right fun _ => exists_congr fun _ => ja_order_access_sat_l kp
  have next {b V T} (ob : M.IsOrdinal b) (v : Ja_order_value_d s b V T) (vC : M.mem V C) :
      ∃ c W L, M.IsOrdinal c ∧ Ja_order_value_d s c W L ∧ M.mem W C ∧ Rw_successor_d V T W L := by
    obtain_dep ⟨c,oc,sb⟩ := KP.ordinal_successor_l kp ob
    obtain_dep ⟨W,L,w⟩ := ja_order_value_exists_l K s c
    have succ := ja_order_successor_l K wf seed tr wo kind ob sb v w
    exact_pack ⟨c,W,L,oc,w,rw_successor_carrier_closed_l kp closed vC (ja_order_coherence_l K wf seed tr wo kind b ob v).1 succ,succ⟩
  have cmp {b c V T W L} (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
      (v : Ja_order_value_d s b V T) (w : Ja_order_value_d s c W L) : M.MemberSubset V W ∨ M.MemberSubset W V := by
    rcases ob.trichotomy kp.1 oc (KP.difference_exists_d kp) (KP.intersection_exists_d kp b c) with eq | bc | cb
    · have e := (ja_order_value_unique_l K ((kp.1.eq_of_same_members b c eq) ▸ v) w).1
      exact .inl (fun x hx => e ▸ hx)
    · exact .inl (ja_order_end_l K wf seed tr wo kind oc bc v w).1
    · exact .inr (ja_order_end_l K wf seed tr wo kind ob cb w v).1
  have closedD : Rd_closed_d D := by
    intro k x y z xd yd zd v hv
    obtain_dep ⟨b,ob,V,T,vC,xV,p⟩ := ((test x).mp xd).2
    obtain_dep ⟨c,oc,W,L,wC,yW,q⟩ := ((test y).mp yd).2
    obtain_dep ⟨d,od,A,Q,aC,zA,r⟩ := ((test z).mp zd).2
    obtain_dep ⟨i,oi,J,F,jC,xJ,yJ,j⟩ : ∃ i, M.IsOrdinal i ∧ ∃ J F, M.mem J C ∧ M.mem x J ∧ M.mem y J ∧
        Ja_order_value_d s i J F := (cmp ob oc p q).elim
      (fun h => ⟨c,oc,W,L,wC,h x xV,yW,q⟩) (fun h => ⟨b,ob,V,T,vC,xV,h y yW,p⟩)
    obtain_dep ⟨c,oc,W,L,wC,xW,yW,zW,w⟩ : ∃ c, M.IsOrdinal c ∧ ∃ W L,
        M.mem W C ∧ M.mem x W ∧ M.mem y W ∧ M.mem z W ∧ Ja_order_value_d s c W L :=
      (cmp oi od j r).elim (fun h => ⟨d,od,A,Q,aC,h x xJ,h y yJ,zA,r⟩)
        (fun h => ⟨i,oi,J,F,jC,xJ,yJ,h z zA,j⟩)
    obtain_dep ⟨d,A,Q,od,p,ac,succ⟩ := next oc w wC
    obtain_dep ⟨E,hE,grow⟩ := (rw_successor_correct_l kp (ja_order_coherence_l K wf seed tr wo kind c oc w).2.1 succ).1
    have vA := (grow v).mpr (.inr ⟨k,x,y,z,(hE x).mpr (.inl xW),(hE y).mpr (.inl yW),(hE z).mpr (.inl zW),hv⟩)
    exact (test v).mpr ⟨trC A ac v vA,d,od,A,Q,ac,vA,p⟩
  obtain_dep ⟨b,W,L,ob,w,wC,successor⟩ := next oa u (jh_step_spec_l K step).2.2
  obtain_dep ⟨A,hA,grow⟩ := (rw_successor_correct_l kp old.2.1 successor).1
  obtain_dep ⟨B,hB,hull⟩ := step
  have basis : M.MemberSubset B D := by
    intro x xb
    have xW := (grow x).mpr (.inl ((hA x).mpr ((hB x).mp xb)))
    exact (test x).mpr ⟨trC W wC x xW,b,ob,W,L,wC,xW,w⟩
  exact ja_order_cut_l K wf sep seed tr wo kind trC ⟨U,(jh_step_spec_l K ⟨B,hB,hull⟩).2.2⟩
    (fun x xC => ((test x).mp ((rd_closure_spec_l K hull).2.2 D closedD basis x xC)).2)

/-- 原相对 Jensen 层本身就是有序微层的载体。其良序本地存在，可以在原层中取最小候选。 -/
theorem ja_level_order_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {s S O a C : M.Domain} (seed : KPair_d M s S O) (tr : M.TransitiveSet S)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O S) (kind : Rw_bound_d S O)
    (oa : M.IsOrdinal a) (level : Ja_value_d S a C) :
    (∃ b R, M.IsOrdinal b ∧ Ja_order_value_d s b C R) ∧ ((∃ x, M.mem x a) → Rd_closed_d C) := by
  revert level C oa
  induction a using wf.induction with
  | h a ih =>
    intro C oa level
    let kp := (KPi.models_iff_l.mp K).1
    rcases oa.classify kp.1 with z | ⟨b,ob,ab⟩ | lim
    · obtain_dep ⟨U,R,u⟩ := ja_order_value_exists_l K s a
      have e := ja_zero_l S K z level
      have f := (ja_order_zero_l K seed z u).1
      exact ⟨⟨a,R,oa,(f.trans e.symm) ▸ u⟩,fun ⟨x,hx⟩ => (z x hx).elim⟩
    · obtain_dep ⟨U,u⟩ := ja_value_exists_l S K b
      obtain_dep ⟨d,R,od,r⟩ := (ih b ab.predecessor_mem ob u).1
      have step := ja_successor_l S K ob ab u level
      exact ⟨ja_order_hull_l K wf sep seed tr wo kind od r step,fun _ => (jh_step_spec_l K step).1⟩
    · have trC := ja_transitive_l S K tr level
      have exists_stage x (xc : M.mem x C) : ∃ b U, M.mem b a ∧ (∃ j, M.mem j b) ∧ Ja_value_d S b U ∧ M.mem x U := by
        obtain_dep ⟨b,ba,U,u,xU⟩ := (ja_limit_l S K lim level x).mp xc
        obtain_dep ⟨c,ca,bc⟩ := lim.2.2 b ba
        obtain_dep ⟨V,v⟩ := ja_value_exists_l S K c
        exact_pack ⟨c,V,ca,⟨b,bc⟩,v,ja_mono_l S K ((oa.mem ca).transitive b bc) u v x xU⟩
      have common {U V b c} (ba : M.mem b a) (ca : M.mem c a) (u : Ja_value_d S b U) (v : Ja_value_d S c V) :
          M.MemberSubset U V ∨ M.MemberSubset V U := by
        rcases oa.wellOrder.linear.compare b ba c ca with e | bc | cb
        · have eq := kp.1.eq_of_same_members b c e
          exact .inl (fun x hx => ja_value_unique_l S K (eq ▸ u) v ▸ hx)
        · exact .inl (ja_mono_l S K ((oa.mem ca).transitive b bc) u v)
        · exact .inr (ja_mono_l S K ((oa.mem ba).transitive c cb) v u)
      have closed : Rd_closed_d C := by
        intro k x y z xc yc zc t ht
        obtain_dep ⟨b,U,ba,bn,u,xU⟩ := exists_stage x xc
        obtain_dep ⟨c,V,ca,cn,v,yV⟩ := exists_stage y yc
        obtain_dep ⟨d,W,da,dn,w,zW⟩ := exists_stage z zc
        obtain_dep ⟨l,A,la,ln,ar,xA,yA⟩ : ∃ l A, M.mem l a ∧ (∃ i, M.mem i l) ∧ Ja_value_d S l A ∧ M.mem x A ∧ M.mem y A :=
          (common ba ca u v).elim (fun h => ⟨c,V,ca,cn,v,h x xU,yV⟩) (fun h => ⟨b,U,ba,bn,u,xU,h y yV⟩)
        obtain_dep ⟨l,A,la,ln,ar,xA,yA,zA⟩ : ∃ l A, M.mem l a ∧ (∃ i, M.mem i l) ∧ Ja_value_d S l A ∧
            M.mem x A ∧ M.mem y A ∧ M.mem z A := (common la da ar w).elim
          (fun h => ⟨d,W,da,dn,w,h x xA,h y yA,zW⟩) (fun h => ⟨l,A,la,ln,ar,xA,yA,h z zW⟩)
        have tA := (ih l la (oa.mem la) ar).2 ln k x y z xA yA zA t ht
        exact (ja_limit_l S K lim level t).mpr ⟨l,la,A,ar,tA⟩
      obtain_dep ⟨i,ia⟩ := lim.2.1
      obtain_dep ⟨V,v⟩ := ja_value_exists_l S K i
      refine ⟨ja_order_cut_l K wf sep seed tr wo kind trC ⟨V,ja_mem_l S K ia v level⟩ ?_,fun _ => closed⟩
      intro x xc
      obtain_dep ⟨b,ba,U,u,xU⟩ := (ja_limit_l S K lim level x).mp xc
      obtain_dep ⟨d,R,od,r⟩ := (ih b ba (oa.mem ba) u).1
      exact_pack ⟨d,od,U,R,ja_mem_l S K ba u level,xU,r⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
