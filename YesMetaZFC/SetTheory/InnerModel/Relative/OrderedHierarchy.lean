import YesMetaZFC.SetTheory.InnerModel.Order.JoinOrder
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! # 从给定良序种子出发的有序 Jensen 微层级 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}}

private noncomputable def ja_order_param_s (φ : S1_binary 0) : S1_binary 1 where
  matrix := {
    code := closedₛ φ.matrix_m Fin.elim0 (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ φ.matrix.delta0.bind_l _ }

private theorem ja_order_param_sat_l (φ : S1_binary 0) (ρ : Env M 1) (x y : M.Domain) :
    (ja_order_param_s φ).schema.denote ρ x y ↔ φ.schema.denote ⟨Fin.elim0,ρ.free⟩ x y := by
  simp only [schema_read, S1_binary.sat_l,ja_order_param_s,S1_binary.matrix_sat_l]
  apply exists_congr
  intro w
  exact Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) φ.matrix.code)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))

private noncomputable def ja_order_insert0_s : Delta0BinarySchema 1 := {
  code := closedₛ .conj (Formula.subset (.bound 1) .newest) <| .conj (.mem (.bound 2) .newest) <|
    Formula.forallMem .newest (.disj (.mem .newest (.bound 2)) (Formula.extensionalEq .newest (.bound 3)))
  delta0 := deltaₛ .conj (.atom ..) (.conj (.mem ..) (.forallMem _ (.disj (.mem ..) (.atom ..)))) }

private noncomputable def ja_order_insert_s : S1_binary 1 := S1_binary.of_delta0 ja_order_insert0_s

private theorem ja_order_insert_sat_l (E : Extensional M) (ρ : Env M 1) (X Y : M.Domain) :
    ja_order_insert_s.schema.denote ρ X Y ↔ ∀ p, M.mem p Y ↔ M.mem p X ∨ p = ρ.bound 0 := by
  rw [ja_order_insert_s,S1_binary.of_delta0_sat_l]
  simp only [ja_order_insert0_s,schema_eval,Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,Formula.satisfies_extensionalEq_iff_eq E]
  exact ⟨fun ⟨h,s,t⟩ p => ⟨t p,fun hp => hp.elim (h p) (fun e => e.symm ▸ s)⟩,
    fun h => ⟨fun p hp => (h p).mpr (.inl hp),(h _).mpr (.inr rfl),fun p => (h p).mp⟩⟩

/-- 每次把同一个种子状态并入前驱微后继的集合，零层因此恰为原种子。 -/
noncomputable def ja_order_op_s : S1_binary 1 :=
  (ja_order_param_s (rd_unary_s .range)).comp
    ((ja_order_param_s rw_state_s).image.comp (ja_order_insert_s.comp (ja_order_param_s rw_join_s)))

private theorem ja_order_op_sat_l (K : M.Models KP) (ρ : Env M 1) (F p : M.Domain) :
    ja_order_op_s.schema.denote ρ F p ↔ ∃ X Y B, Rd_fun_d .range F F F X ∧
      (∀ q, M.mem q Y ↔ ∃ r, M.mem r X ∧ Rw_state_d r q) ∧
      (∀ q, M.mem q B ↔ M.mem q Y ∨ q = ρ.bound 0) ∧ Rw_join_d B p := by
  have state x y : (ja_order_param_s rw_state_s).schema.denote ρ x y ↔ Rw_state_d x y :=
    (ja_order_param_sat_l ..).trans (rw_state_sat_l K ..)
  have im x y := (ja_order_param_s rw_state_s).image_sat_l K ρ x y
    (fun q _ => (rw_state_total_l K q).imp fun r hr => (state q r).mpr hr)
    (fun q _ r s hr hs => rw_state_unique_l K.1 ((state q r).mp hr) ((state q s).mp hs))
  simp only [schema_read, ja_order_op_s,S1_binary.comp_sat_l K,im,state,ja_order_insert_sat_l K.1,
    ja_order_param_sat_l,rd_unary_sat_l K,rw_join_sat_l K]
  exact ⟨fun ⟨X,hX,Y,hY,B,hB,hp⟩ => ⟨X,Y,B,hX,hY,hB,hp⟩,
    fun ⟨X,Y,B,hX,hY,hB,hp⟩ => ⟨X,hX,Y,hY,B,hB,hp⟩⟩

private theorem ja_order_op_total_l (K : M.Models KP) (ρ : Env M 1) (F : M.Domain) :
    ∃ p, ja_order_op_s.schema.denote ρ F p := by
  obtain_dep ⟨X,hX⟩ := rd_fun_exists_l K .range F F F
  have state x y : (ja_order_param_s rw_state_s).schema.denote ρ x y ↔ Rw_state_d x y :=
    (ja_order_param_sat_l ..).trans (rw_state_sat_l K ..)
  obtain_dep ⟨Y,hY⟩ := KP.s1_image_l K (ja_order_param_s rw_state_s) ρ X
    (fun q _ => (rw_state_total_l K q).imp fun r hr => (state q r).mpr hr)
    (fun q _ r s hr hs => rw_state_unique_l K.1 ((state q r).mp hr) ((state q s).mp hs))
  obtain_dep ⟨B,hB⟩ := KP.exists_insert K Y (ρ.bound 0)
  obtain_dep ⟨p,hp⟩ := rw_join_exists_l K B
  exact ⟨p,(ja_order_op_sat_l K ρ F p).mpr ⟨X,Y,B,hX,fun q => (hY q).trans
    (exists_congr fun r => and_congr_right fun _ => state r q),hB,hp⟩⟩

private theorem ja_order_op_unique_l (K : M.Models KP) (ρ : Env M 1) (F p q : M.Domain)
    (hp : ja_order_op_s.schema.denote ρ F p) (hq : ja_order_op_s.schema.denote ρ F q) : p = q := by
  obtain_dep ⟨X,Y,B,hX,hY,hB,hp⟩ := (ja_order_op_sat_l K ρ F p).mp hp
  obtain_dep ⟨X',Y',B',hX',hY',hB',hq⟩ := (ja_order_op_sat_l K ρ F q).mp hq
  cases rd_fun_unique_l K.1 hX hX'
  cases K.1.eq_of_same_members Y Y' (fun x => (hY x).trans (hY' x).symm)
  cases K.1.eq_of_same_members B B' (fun x => (hB x).trans (hB' x).symm)
  exact rw_join_unique_l K.1 hp hq

set_predicate Ja_order_state_d / ja_order_state_m (s a p) in M :=
  ⟪binary_pred_anchor_l[(rc_value_s ja_order_op_s).schema] (constₛ(1,s),a,p,s)⟫

set_predicate Ja_order_value_d / ja_order_value_m (s a U R) in M :=
  ⟪∃ p, Ja_order_state_d(s,a,p) ∧ kpair0_sat_l(p,U,R)⟫

theorem ja_order_state_unique_l (K : M.Models KPi) {s a p q : M.Domain}
    (hp : Ja_order_state_d s a p) (hq : Ja_order_state_d s a q) : p = q := by
  let h := (KPi.models_iff_l.mp K).1
  exact rc_value_unique_l K ja_order_op_s (ja_env_l s) (ja_order_op_unique_l h _)
    ((rc_value_sat_l h.1 ..).mp hp) ((rc_value_sat_l h.1 ..).mp hq)

theorem ja_order_value_unique_l (K : M.Models KPi) {s a U R V S : M.Domain}
    (hp : Ja_order_value_d s a U R) (hq : Ja_order_value_d s a V S) : U = V ∧ R = S := by
  obtain_dep ⟨p,hp,tp⟩ := hp
  obtain_dep ⟨q,hq,tq⟩ := hq
  exact kpair_injective_l M tp (ja_order_state_unique_l K hq hp ▸ tq)

private theorem ja_order_state_equation_l (K : M.Models KPi) {s a p : M.Domain} (hp : Ja_order_state_d s a p) :
    ∃ B, Rw_join_d B p ∧ ∀ q, M.mem q B ↔ q = s ∨ ∃ b, M.mem b a ∧ ∃ r, Ja_order_state_d s b r ∧ Rw_state_d r q := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨F,_,op,rows⟩ := rc_value_equation_l K ja_order_op_s (ja_env_l s) (ja_order_op_unique_l h _)
    ((rc_value_sat_l h.1 ..).mp hp)
  obtain_dep ⟨X,Y,B,hX,hY,hB,join⟩ := (ja_order_op_sat_l h (ja_env_l s) F p).mp op
  refine ⟨B,join,fun q => (hB q).trans (or_comm.trans (or_congr_right ?_))⟩
  constructor
  · intro hq
    obtain_dep ⟨r,hr,succ⟩ := (hY q).mp hq
    obtain_dep ⟨b,br⟩ := (hX r).mp hr
    obtain_dep ⟨ba,rv⟩ := (rows b r).mp br
    exact ⟨b,ba,r,(rc_value_sat_l h.1 ..).mpr rv,succ⟩
  · rintro ⟨b,ba,r,rv,succ⟩
    exact (hY q).mpr ⟨r,(hX r).mpr ⟨b,(rows b r).mpr ⟨ba,(rc_value_sat_l h.1 ..).mp rv⟩⟩,succ⟩

theorem ja_order_value_exists_l (K : M.Models KPi) (s a : M.Domain) : ∃ U R, Ja_order_value_d s a U R := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨p,hp⟩ := rc_value_exists_l K ja_order_op_s (ja_env_l s) (ja_order_op_total_l h _) (ja_order_op_unique_l h _) a
  have state : Ja_order_state_d s a p := (rc_value_sat_l h.1 ..).mpr hp
  obtain_dep ⟨_,⟨U,R,_,_,tag⟩,_⟩ := ja_order_state_equation_l K state
  exact ⟨U,R,p,state,tag⟩

theorem ja_order_value_equation_l (K : M.Models KPi) {s C O a U R : M.Domain} (seed : KPair_d M s C O)
    (v : Ja_order_value_d s a U R) : ∃ B, Rp_union_d false B U ∧ Rp_union_d true B R ∧
      ∀ A S, Rd_entry_d A S B ↔ (A = C ∧ S = O) ∨
        ∃ b, M.mem b a ∧ ∃ V T, Ja_order_value_d s b V T ∧ Rw_successor_d V T A S := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨p,state,tag⟩ := v
  obtain_dep ⟨B,join,bs⟩ := ja_order_state_equation_l K state
  refine ⟨B,(join.coordinates_l tag).1,(join.coordinates_l tag).2,fun A S => ?_⟩
  constructor
  · rintro ⟨q,z,qB⟩
    rcases (bs q).mp qB with rfl | ⟨b,ba,r,rv,step⟩
    · exact .inl (kpair_injective_l M z seed)
    · obtain_dep ⟨_,⟨V,T,_,_,rt⟩,_⟩ := ja_order_state_equation_l K rv
      exact .inr ⟨b,ba,V,T,⟨r,rv,rt⟩,(rw_state_pair_l h.1 rt z).mp step⟩
  · rintro (⟨rfl,rfl⟩ | ⟨b,ba,V,T,⟨r,rv,rt⟩,step⟩)
    · exact ⟨s,seed,(bs s).mpr (.inl rfl)⟩
    · obtain_dep ⟨q,z⟩ := (kp_pair_l h).total A S
      exact ⟨q,z,(bs q).mpr (.inr ⟨b,ba,r,rv,(rw_state_pair_l h.1 rt z).mpr step⟩)⟩

/-- 种子与各前驱的微后继构成同一端延拓链。保留每个前驱微后继的实际初段关系。 -/
theorem ja_order_coherence_l (K : M.Models KPi) (wf : WellFounded M.mem) {s C O : M.Domain}
    (seed : KPair_d M s C O) (tr : M.TransitiveSet C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O C) (hb : Rw_bound_d C O)
    (a : M.Domain) (oa : M.IsOrdinal a) {U R : M.Domain} (v : Ja_order_value_d s a U R) :
    M.TransitiveSet U ∧ M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) R U ∧ Rw_bound_d U R ∧
      Rw_end_d C O U R ∧ ∀ b, M.mem b a → ∀ V T A S,
        Ja_order_value_d s b V T → Rw_successor_d V T A S → Rw_end_d A S U R := by
  revert v R U oa
  induction a using wf.induction with
  | h a ih =>
    intro oa U R v
    let h := (KPi.models_iff_l.mp K).1
    obtain_dep ⟨B,hu,hr,read⟩ := ja_order_value_equation_l K seed v
    have prev b ba V T (t : Ja_order_value_d s b V T) := ih b ba (oa.mem ba) t
    have state A S (e : Rd_entry_d A S B) : M.TransitiveSet A ∧ M.IsSetCodedWellOrder (kp_pair_l h) S A ∧
        Rw_bound_d A S ∧ Rw_end_d C O A S := by
      rcases (read A S).mp e with ⟨rfl,rfl⟩ | ⟨b,ba,V,T,t,step⟩
      · exact ⟨tr,wo,hb,rw_end_refl_l (fun _ _ => hb.entry_l)⟩
      · obtain_dep ⟨tt,wT,_,init,_⟩ := prev b ba V T t
        have next := (rw_successor_correct_l h wT step).2
        exact ⟨rw_successor_transitive_l h tt step,next.1,rw_successor_bounded_l step,rw_end_trans_l init next.2⟩
    have coord A S (e : Rd_entry_d A S B) x y (xy : Rd_entry_d x y S) := (state A S e).2.2.1.entry_l xy
    have chain A S D F (e : Rd_entry_d A S B) (f : Rd_entry_d D F B) : Rw_end_d A S D F ∨ Rw_end_d D F A S := by
      rcases (read A S).mp e with ⟨rfl,rfl⟩ | ⟨b,ba,V,T,t,step⟩
      · exact .inl (state D F f).2.2.2
      rcases (read D F).mp f with ⟨rfl,rfl⟩ | ⟨c,ca,W,L,l,next⟩
      · exact .inr (state A S e).2.2.2
      rcases oa.wellOrder.linear.compare b ba c ca with same | bc | cb
      · have eq := h.1.eq_of_same_members b c same
        subst c
        obtain ⟨rfl,rfl⟩ := ja_order_value_unique_l K t l
        obtain ⟨rfl,rfl⟩ := rw_successor_unique_l h.1 step next
        exact .inl (rw_end_refl_l (coord _ _ e))
      · have w := prev c ca W L l
        exact .inl (rw_end_trans_l (w.2.2.2.2 b bc V T A S t step) (rw_successor_correct_l h w.2.1 next).2.2)
      · have w := prev b ba V T t
        exact .inr (rw_end_trans_l (w.2.2.2.2 c cb W L D F l next) (rw_successor_correct_l h w.2.1 step).2.2)
    refine ⟨?_,(rw_join_wellorder_l h hu hr (fun A S e => (state A S e).2.1) coord chain).1,?_,
      rw_join_end_l hu hr coord chain ((read C O).mpr (.inl ⟨rfl,rfl⟩)),?_⟩
    · intro x xu y yx
      obtain_dep ⟨A,S,e,xA⟩ := (rp_union_entry_l hu x).mp xu
      exact (rp_union_entry_l hu y).mpr ⟨A,S,e,(state A S e).1 x xA y yx⟩
    · intro p pr
      obtain_dep ⟨A,S,e,pS⟩ := (rp_union_entry_l hr p).mp pr
      obtain_dep ⟨x,xA,y,yA,tag⟩ := (state A S e).2.2.1 p pS
      exact ⟨x,(rp_union_entry_l hu x).mpr ⟨A,S,e,xA⟩,y,(rp_union_entry_l hu y).mpr ⟨A,S,e,yA⟩,tag⟩
    · intro b ba V T A S t step
      exact rw_join_end_l hu hr coord chain ((read A S).mpr (.inr ⟨b,ba,V,T,t,step⟩))

theorem ja_order_end_l (K : M.Models KPi) (wf : WellFounded M.mem) {s C O a b U R V S : M.Domain}
    (seed : KPair_d M s C O) (tr : M.TransitiveSet C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O C) (hb : Rw_bound_d C O)
    (ob : M.IsOrdinal b) (ab : M.mem a b) (u : Ja_order_value_d s a U R) (v : Ja_order_value_d s b V S) :
    Rw_end_d U R V S := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨A,T,step⟩ := rw_successor_exists_l h U R
  have old := ja_order_coherence_l K wf seed tr wo hb a (ob.mem ab) u
  have new := ja_order_coherence_l K wf seed tr wo hb b ob v
  exact rw_end_trans_l (rw_successor_correct_l h old.2.1 step).2.2 (new.2.2.2.2 a ab U R A T u step)

theorem ja_order_mem_l (K : M.Models KPi) (wf : WellFounded M.mem) {s C O a b U R V S : M.Domain}
    (seed : KPair_d M s C O) (tr : M.TransitiveSet C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O C) (hb : Rw_bound_d C O)
    (ob : M.IsOrdinal b) (ab : M.mem a b) (u : Ja_order_value_d s a U R) (v : Ja_order_value_d s b V S) :
    M.mem U V := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨A,T,step⟩ := rw_successor_exists_l h U R
  have old := ja_order_coherence_l K wf seed tr wo hb a (ob.mem ab) u
  have new := ja_order_coherence_l K wf seed tr wo hb b ob v
  obtain_dep ⟨D,hd,sub⟩ := (rw_successor_correct_l h old.2.1 step).1
  exact (new.2.2.2.2 a ab U R A T u step).1 U ((sub U).mpr (.inl hd.predecessor_mem))

theorem ja_order_zero_l (K : M.Models KPi) {s C O a U R : M.Domain} (seed : KPair_d M s C O)
    (zero : ∀ x, ¬ M.mem x a) (v : Ja_order_value_d s a U R) : U = C ∧ R = O := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨B,hu,hr,read⟩ := ja_order_value_equation_l K seed v
  have seedOnly A T (e : Rd_entry_d A T B) : A = C ∧ T = O :=
    ((read A T).mp e).resolve_right (fun ⟨b,ba,_⟩ => zero b ba)
  have sec := (read C O).mpr (.inl ⟨rfl,rfl⟩)
  refine ⟨h.1.eq_of_same_members U C (fun x => (rp_union_entry_l hu x).trans ?_),
    h.1.eq_of_same_members R O (fun x => (rp_union_entry_l hr x).trans ?_)⟩
  · exact ⟨fun ⟨A,T,e,hx⟩ => (seedOnly A T e).1 ▸ hx,fun hx => ⟨C,O,sec,hx⟩⟩
  · exact ⟨fun ⟨A,T,e,hx⟩ => (seedOnly A T e).2 ▸ hx,fun hx => ⟨C,O,sec,hx⟩⟩

theorem ja_order_successor_l (K : M.Models KPi) (wf : WellFounded M.mem) {s C O a b U R V S : M.Domain}
    (seed : KPair_d M s C O) (tr : M.TransitiveSet C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O C) (hb : Rw_bound_d C O)
    (oa : M.IsOrdinal a) (ab : M.SuccessorOf b a) (u : Ja_order_value_d s a U R) (v : Ja_order_value_d s b V S) :
    Rw_successor_d U R V S := by
  let h := (KPi.models_iff_l.mp K).1
  have old := ja_order_coherence_l K wf seed tr wo hb a oa u
  obtain_dep ⟨A,T,step⟩ := rw_successor_exists_l h U R
  have next := (rw_successor_correct_l h old.2.1 step).2.2
  obtain_dep ⟨B,hu,hr,read⟩ := ja_order_value_equation_l K seed v
  have bound D L (e : Rd_entry_d D L B) : Rw_bound_d D L := by
    rcases (read D L).mp e with ⟨rfl,rfl⟩ | ⟨_,_,_,_,_,p⟩
    · exact hb
    · exact rw_successor_bounded_l p
  have top D L (e : Rd_entry_d D L B) : Rw_end_d D L A T := by
    rcases (read D L).mp e with ⟨rfl,rfl⟩ | ⟨c,cb,E,Q,w,d⟩
    · exact rw_end_trans_l old.2.2.2.1 next
    rcases (ab c).mp cb with ca | eq
    · exact rw_end_trans_l (old.2.2.2.2 c ca E Q D L w d) next
    · have eq := h.1.eq_of_same_members c a eq
      subst c
      obtain ⟨rfl,rfl⟩ := ja_order_value_unique_l K w u
      obtain ⟨rfl,rfl⟩ := rw_successor_unique_l h.1 d step
      exact rw_end_refl_l (fun _ _ => (rw_successor_bounded_l step).entry_l)
  obtain ⟨rfl,rfl⟩ := rw_join_top_l h.1 hu hr bound
    ((read A T).mpr (.inr ⟨a,ab.predecessor_mem,U,R,u,step⟩)) top
  exact step

theorem ja_order_limit_l (K : M.Models KPi) (wf : WellFounded M.mem) {s C O a U R : M.Domain}
    (seed : KPair_d M s C O) (tr : M.TransitiveSet C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (KPi.models_iff_l.mp K).1) O C) (hb : Rw_bound_d C O)
    (lim : M.IsLimitOrdinal a) (v : Ja_order_value_d s a U R) (x : M.Domain) :
    M.mem x U ↔ ∃ b, M.mem b a ∧ ∃ V T, Ja_order_value_d s b V T ∧ M.mem x V := by
  obtain_dep ⟨B,hu,_,read⟩ := ja_order_value_equation_l K seed v
  refine ⟨fun hx => ?_,fun ⟨b,ba,V,T,w,hx⟩ => (ja_order_end_l K wf seed tr wo hb lim.1 ba w v).1 x hx⟩
  obtain_dep ⟨D,S,e,xd⟩ := (rp_union_entry_l hu x).mp hx
  rcases (read D S).mp e with ⟨rfl,rfl⟩ | ⟨b,ba,V,T,w,step⟩
  · obtain_dep ⟨b,ba⟩ := lim.2.1
    obtain_dep ⟨A,L,h⟩ := ja_order_value_exists_l K s b
    exact_pack ⟨b,ba,A,L,h,(ja_order_coherence_l K wf seed tr wo hb b (lim.1.mem ba) h).2.2.2.1.1 x xd⟩
  · obtain_dep ⟨c,ca,bc⟩ := lim.2.2 b ba
    obtain_dep ⟨A,L,h⟩ := ja_order_value_exists_l K s c
    exact_pack ⟨c,ca,A,L,h,((ja_order_coherence_l K wf seed tr wo hb c (lim.1.mem ca) h).2.2.2.2 b bc V T D S w step).1 x xd⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
