import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchorTotal
import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 同一数字表上的参数匹配与反射检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Descriptive InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Il_anchor_range_fail_d / il_anchor_range_fail_m (E one i b) in M using ext :=
  ⟪i ∈ E ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b,one)⟫

variable (ext : Extensional M) in
private set_predicate Il_anchor_edge_fail_d / il_anchor_edge_fail_m (E S one v:6) in M using ext :=
  ⟪v[0] ∈ E ∧ v[1] ∈ E ∧ rd_entry0_sat_l(v[1] ,v[0] ,S) ∧
    kpair0_sat_l(v[4] ,v[3] ,v[2] ) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(v[5] ,one)⟫

variable (ext : Extensional M) in
private set_predicate Il_anchor_back_fail_d / il_anchor_back_fail_m (ω E S one v:8) in M using ext :=
  ⟪v[0] ∈ E ∧ v[1] ∈ ω ∧ kpair0_sat_l(v[3] ,v[0] ,v[1] ) ∧
    kpair0_sat_l(v[4] ,v[1] ,v[2] ) ∧ Formula.satisfies_extensionalEq_iff_eq(v[7] ,one) ∧
    ¬ (v[5] ∈ E ∧ rd_entry0_sat_l(v[5] ,v[0] ,S) ∧
      Formula.satisfies_extensionalEq_iff_eq(v[6] ,v[1] ))⟫

private def il_anchor_range_tpl_m : Nr_tpl 3 4 2 where
  guard := il_anchor_range_fail_m (.bound 3) (.bound 6) (.bound 0) (.bound 2)
  closed := il_anchor_range_fail_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  bounded := .conj (.mem ..) (.neg (.atom ..))
  tag := fun i => ([4,5] : List (Fin 7)).get i
  key := fun i => ([0,1] : List (Fin 7)).get i
  value := Fin.succ

private def il_anchor_edge_tpl_m : Nr_tpl 6 5 3 where
  guard := il_anchor_edge_fail_m (.bound 6) (.bound 7) (.bound 10) (fun i => .bound (i.castAdd 5))
  closed := il_anchor_edge_fail_m_freeClosed _ _ _ _ rfl rfl rfl (fun _ => rfl)
  bounded := .conj (.mem ..) (.conj (.mem ..) (.conj (rd_entry0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.neg (.atom ..)))))
  tag := fun i => ([8,8,9] : List (Fin 11)).get i
  key := fun i => ([0,1,4] : List (Fin 11)).get i
  value := fun i => ([2,3,5] : List (Fin 6)).get i

private def il_anchor_back_tpl_m : Nr_tpl 8 8 5 where
  guard := il_anchor_back_fail_m (.bound 8) (.bound 9) (.bound 10) (.bound 15) (fun i => .bound (i.castAdd 8))
  closed := il_anchor_back_fail_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl (fun _ => rfl)
  bounded := .conj (.mem ..) (.conj (.mem ..) (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (.atom ..) (.neg (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.atom ..))))))))
  tag := fun i => ([11,13,14,12,11] : List (Fin 16)).get i
  key := fun i => ([0,1,4,3,5] : List (Fin 16)).get i
  value := fun i => ([2,7,7,5,6] : List (Fin 8)).get i

def il_anchor_rules_m (ω A k E S tF tG dt rt one : M.Domain) : List (Af_rule M) :=
  [il_anchor_range_tpl_m.rule_m A k (fun i => [E,tF,dt,one].get i),
    il_anchor_edge_tpl_m.rule_m A k (fun i => [E,S,tF,rt,one].get i),
    il_anchor_back_tpl_m.rule_m A k (fun i => [ω,E,S,tF,tG,dt,rt,one].get i)]

/-- 后向条件先读覆盖证人，再在同一实数上读取该证人的匹配像。 -/
theorem il_anchor_rules_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A k I J E S tF tG dt rt one D R F G f : M.Domain} {X Y : Nat → M.Domain}
    (ref : Wc_iso_d I J A k) (iw : M.MemberSubset I ω) (ew : M.MemberSubset E ω)
    (ωA : M.MemberSubset ω A) (box : M.MemberSubset (X 1) A) (grid : Nr_grid_d ω X Y)
    (dw : M.MemberSubset D ω) (ff : Fn0_d ω ω f) (map : Fn0_d ω ω F) (wit : Fn0_d (X 1) ω G)
    (ow : M.mem one ω) (dom : Nr_bits_read_d A k f one ω dt D) (edge : Nr_bits_read_d A k f one (X 1) rt R)
    (colF : ∀ i, M.mem i ω → ∀ x, (Nr_tag_value_d A k f tF i x ↔ Rd_entry_d i x F))
    (colG : ∀ p, M.mem p (X 1) → ∀ j, (Nr_tag_value_d A k f tG p j ↔ Rd_entry_d p j G))
    (keyD : ∀ x p, M.mem x ω → KPair_d M p dt x → M.mem p A)
    (keyR : ∀ x p, M.mem x (X 1) → KPair_d M p rt x → M.mem p A) :
    (∀ r ∈ il_anchor_rules_m ω A k E S tF tG dt rt one, ¬ r.reject_d f) ↔
      Il_anchor_check_d E S D R F G := by
  classical
  let a (i : Fin 4) : M.Domain := [E,tF,dt,one].get i
  let b (i : Fin 5) : M.Domain := [E,S,tF,rt,one].get i
  let c (i : Fin 8) : M.Domain := [ω,E,S,tF,tG,dt,rt,one].get i
  have guard₀ (v : Fin 3 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 3 4 (fun _ => M.Domain) v a,fun _ => A⟩ : Env M 7)
        il_anchor_range_tpl_m.guard ↔ Il_anchor_range_fail_d E one (v 0) (v 2) :=
    il_anchor_range_fail_sat_l ext _ (.bound 3) (.bound 6) (.bound 0) (.bound 2)
  have guard₁ (v : Fin 6 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 6 5 (fun _ => M.Domain) v b,fun _ => A⟩ : Env M 11)
        il_anchor_edge_tpl_m.guard ↔ Il_anchor_edge_fail_d E S one v := by
    have h := il_anchor_edge_fail_sat_l ext
      (⟨@Fin.addCases 6 5 (fun _ => M.Domain) v b,fun _ => A⟩ : Env M 11)
      (.bound 6) (.bound 7) (.bound 10) (fun i => .bound (i.castAdd 5))
    simpa only [il_anchor_edge_tpl_m,Definitional.Term.eval,Fin.addCases_left] using! h
  have guard₂ (v : Fin 8 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 8 8 (fun _ => M.Domain) v c,fun _ => A⟩ : Env M 16)
        il_anchor_back_tpl_m.guard ↔ Il_anchor_back_fail_d ω E S one v := by
    have h := il_anchor_back_fail_sat_l ext
      (⟨@Fin.addCases 8 8 (fun _ => M.Domain) v c,fun _ => A⟩ : Env M 16)
      (.bound 8) (.bound 9) (.bound 10) (.bound 15) (fun i => .bound (i.castAdd 8))
    simpa only [il_anchor_back_tpl_m,Definitional.Term.eval,Fin.addCases_left] using! h
  have r₀ := il_anchor_range_tpl_m.rule_l (k := k) ext ωA ff a
  have r₁ := il_anchor_edge_tpl_m.rule_l (k := k) ext ωA ff b
  have r₂ := il_anchor_back_tpl_m.rule_l (k := k) ext ωA ff c
  refine ⟨fun ok => ?_,fun check r hr => ?_⟩
  · have good₀ := (not_congr r₀).mp (ok _ (.head _))
    have good₁ := (not_congr r₁).mp (ok _ (.tail _ (.head _)))
    have good₂ := (not_congr r₂).mp (ok _ (.tail _ (.tail _ (.head _))))
    refine ⟨?_,?_,?_⟩
    · intro i x iE ix
      apply Classical.byContradiction
      intro xD
      have xw := (map.bound_l ix).2
      obtain ⟨v,l,c,lv⟩ := nr_tag_value_exists_l pair iw ref ff (keyD x · xw)
      have read : Nr_tag_value_d A k f dt x v := ⟨l,c,lv⟩
      let vals : List {u : M.Domain // M.mem u A} :=
        [⟨i,ωA i (ew i iE)⟩,⟨x,ωA x xw⟩,⟨v,ωA v (ff.bound_l lv).2⟩]
      let w : Fin 3 → M.Domain := fun j => (vals.get j).val
      refine good₀ ⟨w,fun j => (vals.get j).property,(guard₀ w).mpr
        ⟨iE,fun h => xD ((nr_bit_eq_l ext ref ff dom xw read).mp h)⟩,?_⟩
      intro j
      exact Fin.cases ((colF i (ew i iE) x).mpr ix) (Fin.cases read (fun j => Fin.elim0 j)) j
    · intro i j x y iE jE ix jy ji
      apply Classical.byContradiction
      intro yx
      have xw := (map.bound_l ix).2
      have yw := (map.bound_l jy).2
      obtain ⟨p,hp⟩ := pair y x
      have pX := (grid.square_l p).mpr ⟨y,yw,x,xw,hp⟩
      obtain ⟨v,l,c,lv⟩ := nr_tag_value_exists_l pair iw ref ff (keyR p · pX)
      have read : Nr_tag_value_d A k f rt p v := ⟨l,c,lv⟩
      let vals : List {u : M.Domain // M.mem u A} :=
        [⟨i,ωA i (ew i iE)⟩,⟨j,ωA j (ew j jE)⟩,⟨x,ωA x xw⟩,⟨y,ωA y yw⟩,
          ⟨p,box p pX⟩,⟨v,ωA v (ff.bound_l lv).2⟩]
      let w : Fin 6 → M.Domain := fun n => (vals.get n).val
      refine good₁ ⟨w,fun n => (vals.get n).property,(guard₁ w).mpr
        ⟨iE,jE,ji,hp,fun h => yx ((nr_edge_eq_l ext ref ff grid edge yw xw hp read).mp h)⟩,?_⟩
      intro n
      exact Fin.cases ((colF i (ew i iE) x).mpr ix) (Fin.cases ((colF j (ew j jE) y).mpr jy)
        (Fin.cases read (fun n => Fin.elim0 n))) n
    · intro i x y p j iE ix yD yx ip pj
      apply Classical.byContradiction
      intro no
      have iω := ew i iE
      have xω := (map.bound_l ix).2
      have yω := dw y yD
      have jω := (wit.bound_l pj).2
      have pX := (grid.square_l p).mpr ⟨i,iω,y,yω,ip⟩
      obtain ⟨q,qc,qR⟩ := yx
      have qX := (grid.square_l q).mpr ⟨y,yω,x,xω,qc⟩
      obtain ⟨v,vω,jv⟩ := map.2.1 j jω
      let vals : List {u : M.Domain // M.mem u A} :=
        [⟨i,ωA i iω⟩,⟨y,ωA y yω⟩,⟨x,ωA x xω⟩,⟨p,box p pX⟩,⟨q,box q qX⟩,
          ⟨j,ωA j jω⟩,⟨v,ωA v vω⟩,⟨one,ωA one ow⟩]
      let w : Fin 8 → M.Domain := fun n => (vals.get n).val
      have fail : ¬ (M.mem j E ∧ Rd_entry_d j i S ∧ v = y) :=
        fun ⟨jE,ji,h⟩ => no ⟨jE,ji,h ▸ jv⟩
      refine good₂ ⟨w,fun n => (vals.get n).property,(guard₂ w).mpr ⟨iE,yω,ip,qc,rfl,fail⟩,?_⟩
      intro n
      exact Fin.cases ((colF i iω x).mpr ix) (Fin.cases ((dom y yω).mpr yD) (Fin.cases ((edge q qX).mpr qR)
        (Fin.cases ((colG p pX j).mpr pj) (Fin.cases ((colF j jω v).mpr jv) (fun n => Fin.elim0 n))))) n
  · rcases List.mem_cons.mp hr with eq | hr
    · subst r
      apply (not_congr r₀).mpr
      rintro ⟨v,_,h,read⟩
      obtain ⟨iE,no⟩ := (guard₀ v).mp h
      have ix := (colF (v 0) (ew (v 0) iE) (v 1)).mp (read 0)
      have hbit : Nr_tag_value_d A k f dt (v 1) (v 2) := read 1
      exact no ((nr_bit_eq_l ext ref ff dom (map.bound_l ix).2 hbit).mpr (check.1 _ _ iE ix))
    · rcases List.mem_cons.mp hr with eq | hr
      · subst r
        apply (not_congr r₁).mpr
        rintro ⟨v,_,h,read⟩
        obtain ⟨iE,jE,ji,hp,no⟩ := (guard₁ v).mp h
        have ix := (colF (v 0) (ew (v 0) iE) (v 2)).mp (read 0)
        have jy := (colF (v 1) (ew (v 1) jE) (v 3)).mp (read 1)
        have hbit : Nr_tag_value_d A k f rt (v 4) (v 5) := read 2
        exact no ((nr_edge_eq_l ext ref ff grid edge (map.bound_l jy).2 (map.bound_l ix).2 hp hbit).mpr
          (check.2.1 _ _ _ _ iE jE ix jy ji))
      · have eq := List.mem_singleton.mp hr
        subst r
        apply (not_congr r₂).mpr
        rintro ⟨v,_,h,read⟩
        obtain ⟨iE,yω,cp,cq,yes,no⟩ := (guard₂ v).mp h
        have iω := ew (v 0) iE
        have ix := (colF (v 0) iω (v 2)).mp (read 0)
        have hD : Nr_tag_value_d A k f dt (v 1) (v 7) := read 1
        have hR : Nr_tag_value_d A k f rt (v 4) (v 7) := read 2
        have pX := (grid.square_l (v 3)).mpr ⟨v 0,iω,v 1,yω,cp⟩
        have pj := (colG (v 3) pX (v 5)).mp (read 3)
        have jω := (wit.bound_l pj).2
        have jv := (colF (v 5) jω (v 6)).mp (read 4)
        obtain ⟨jE,ji,jy⟩ := check.2.2 _ _ _ _ _ iE ix ((nr_bit_eq_l ext ref ff dom yω hD).mp yes)
          ((nr_edge_eq_l ext ref ff grid edge yω (map.bound_l ix).2 cq hR).mp yes) cp pj
        exact no ⟨jE,ji,map.2.2 _ jω _ (map.bound_l jv).2 _ yω jv jy⟩

end YesMetaZFC.SetTheory.Pmax
