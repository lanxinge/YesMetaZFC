import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightCode
import YesMetaZFC.Model.SetTheory.Relations.NumericBitRead
import YesMetaZFC.Model.SetTheory.Relations.NumericRowSlot
import YesMetaZFC.Model.SetTheory.Relations.NumericProgramImage
import YesMetaZFC.SetTheory.Descriptive.Analytic.OrdinalBound

/-! # 末行序数边的固定地址和有限读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}}

/-- 固定传递编号直接给出自然数对到序数边列的整张地址图。 -/
theorem il_height_address_l (kp : M.Models KP) {ω P A E S k t : M.Domain}
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (keys : ∀ p r, M.mem p P → KPair_d M r t p → M.mem r A) :
    ∃ J, M.IsSetFunctionFromTo (kp_pair_l kp) J P ω ∧
      ∀ a b i, Ab_address0_d P J a b i ↔ ∃ p, M.mem p P ∧ KPair_d M p a b ∧ Nr_tag_coord_d A k t p i := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ[nr_tag_coord_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] nr_tag_coord_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ nr_tag_coord_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [A,k,t].get i,fun _ => A⟩
  have sat p i : φ.toBinarySchema.denote ρ p i ↔ Nr_tag_coord_d A k t p i :=
    readₛ nr_tag_coord_sat_l (hE := kp.1) ..
  obtain ⟨J,fn,read⟩ := co_bounded_graph_l kp φ ρ (A := P) (B := ω) (by
    intro p pP
    obtain ⟨r,tag⟩ := (kp_pair_l kp).total t p
    have rA := keys p r pP tag
    obtain ⟨i,iE,ir⟩ := ref.onto r rA
    exact ⟨i,ew i iE,(sat p i).mpr ⟨r,rA,tag,ir⟩⟩) (by
    intro p _ i j ip jp
    obtain ⟨a,aA,tag,ia⟩ := (sat p i).mp ip
    obtain ⟨b,bA,tag',jb⟩ := (sat p j).mp jp
    have eq := kpair_unique_l M kp.1 tag tag'
    exact ref.injective i (ref.function.bound_l ia).1 j (ref.function.bound_l jb).1 a aA ia (eq.symm ▸ jb))
  exact ⟨J,fn0_function_l kp fn,fun a b i => exists_congr fun p =>
    ⟨fun ⟨pP,tag,pi⟩ => ⟨pP,tag,(sat p i).mp ((read p i).mp pi).2⟩,
      fun ⟨pP,tag,h⟩ => ⟨pP,tag,(read p i).mpr ⟨pP,(sat p i).mpr h⟩⟩⟩⟩

private def il_height_edge_tpl_m : Nr_tpl 9 10 4 where
  guard := .conj (.mem (.bound 1) (.bound 10)) <| .conj (rd_entry0_m (.bound 0) (.bound 1) (.bound 12)) <|
    .conj (nr_slot_m (20 : Fin 24) (.bound 9) (.bound 1) (.bound 2)) <| .conj (.mem (.bound 3) (.bound 11)) <|
    .conj (rd_entry0_m (.bound 4) (.bound 3) (.bound 12)) <|
    .conj (kpair0_m (.bound 6) (.bound 5) (.bound 2)) <|
    .neg (.iff (Formula.extensionalEq (.bound 7) (.bound 18)) (Formula.extensionalEq (.bound 8) (.bound 18)))
  closed := ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,nr_slot_closed_l _ _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  bounded := .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <| .conj (nr_slot_delta_l ..) <| .conj (.mem ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .neg (.iff (.atom ..) (.atom ..))
  tag := fun i => ([13,15,16,17] : List (Fin 19)).get i
  key := fun i => ([14,4,6,3] : List (Fin 19)).get i
  value := fun i => ([0,5,7,8] : List (Fin 9)).get i

def il_height_edge_rule_m (ω A p q k ts z tm te th one : M.Domain) : Af_rule M :=
  il_height_edge_tpl_m.rule_m A k (fun i => [ω,p,q,k,ts,z,tm,te,th,one].get i)

theorem il_height_edge_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ω A p q k ts z tm te th one : M.Domain) :
    Af_rule.image_m e (il_height_edge_rule_m ω A p q k ts z tm te th one) =
      il_height_edge_rule_m (e ω) (e A) (e p) (e q) (e k) (e ts) (e z) (e tm) (e te) (e th) (e one) := by
  simp only [il_height_edge_rule_m,Nr_tpl.rule_image_l,Function.comp_def,nr_list_arg_image_l]
  rfl

/-- 一条四次查读规则把固定地址上的位锁定为实际末行序数边。 -/
theorem il_height_edge_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k D R B F H O ts z tm te th one f j p : M.Domain} {X Y : Nat → M.Domain} {e : Rt_env ω 23}
    (g : Nr_grid_d ω X Y) (ref : Wc_iso_d E S A k) (ew : M.MemberSubset E ω) (ωA : M.MemberSubset ω A)
    (rows : M.MemberSubset (X 23) A) (sq : M.MemberSubset (X 1) A)
    (ke : ∀ t q r, (t = te ∨ t = th) → M.mem q (X 1) → KPair_d M r t q → M.mem r A)
    (ff : Fn0_d ω ω f) (select : Nr_tag_value_d A k f ts z j) (jp : Rd_entry_d j p k)
    (pP : M.mem p (X 23)) (ep : Rt_tuple_d (fun l => (e l).val) p)
    (iso : Wc_iso_d D R B F) (slot : Rd_entry_d (e 20).val O F)
    (anchor : Il_anchor0_d E S D R H) (cp : Cp0_d E D B H F k)
    (readH : ∀ i, M.mem i E → ∀ x, Rd_entry_d i x H ↔ Nr_tag_value_d A k f tm i x)
    (readR : Nr_bits_read_d A k f one (X 1) te R) :
    ¬ (il_height_edge_rule_m ω A (X 23) (X 1) k ts z tm te th one).reject_d f ↔
      Nr_bits_read_d A k f one (X 1) th O := by
  let args (i : Fin 10) : M.Domain := [ω,X 23,X 1,k,ts,z,tm,te,th,one].get i
  have guard (v : Fin 9 → M.Domain) :
      Formula.satisfies (⟨@Fin.addCases 9 10 (fun _ => M.Domain) v args,fun _ => A⟩ : Env M 19)
        il_height_edge_tpl_m.guard ↔
      M.mem (v 1) (X 23) ∧ Rd_entry_d (v 0) (v 1) k ∧
      (∃ η : Rt_env ω 23, Rt_tuple_d (fun l => (η l).val) (v 1) ∧ (η 20).val = v 2) ∧
      M.mem (v 3) (X 1) ∧ Rd_entry_d (v 4) (v 3) k ∧ KPair_d M (v 6) (v 5) (v 2) ∧
      ¬ (v 7 = one ↔ v 8 = one) := by
    simp only [il_height_edge_tpl_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l ext,
      nr_slot_sat_l ext,kpair0_sat_l ext,Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    rfl
  have rule := il_height_edge_tpl_m.rule_l (k := k) ext ωA ff args
  have owned {i q x} (iq : Rd_entry_d i q k) (ix : Rd_entry_d i x H) : Rd_entry_d x q F :=
    (cp.value_l anchor.1 iso.function ix).mp iq
  constructor
  · intro pass q qQ
    obtain ⟨i,iE,iq⟩ := ref.onto q (sq q qQ)
    obtain ⟨x,xD,ix⟩ := anchor.1.2.1 i iE
    have rx := (readH i iE x).mp ix
    have xω : M.mem x ω := by
      obtain ⟨_,_,vx⟩ := rx
      exact (ff.bound_l vx).2
    obtain ⟨r,tag⟩ := pair x (e 20).val
    have rQ := (g.square_l r).mpr ⟨x,xω,(e 20).val,(e 20).property,tag⟩
    obtain ⟨u,ur⟩ := nr_tag_value_exists_l pair ew ref ff (fun r' h => ke te r r' (.inl rfl) rQ h)
    obtain ⟨v,vr⟩ := nr_tag_value_exists_l pair ew ref ff (fun r' h => ke th q r' (.inr rfl) qQ h)
    have uO : u = one ↔ M.mem q O :=
      (nr_edge_eq_l ext ref ff g readR xω (e 20).property tag ur).trans
        (iso.member x xD (e 20).val (iso.function.bound_l slot).1 q (iso.function.bound_l (owned iq ix)).2
          O (iso.function.bound_l slot).2 (owned iq ix) slot)
    have uv : u = one ↔ v = one := Classical.byContradiction fun bad => by
      apply (not_congr rule).mp pass
      obtain ⟨_,_,sel⟩ := id select
      obtain ⟨_,_,ru⟩ := id ur
      obtain ⟨_,_,rv⟩ := id vr
      let vals : List {a : M.Domain // M.mem a A} := [⟨j,ωA j (ff.bound_l sel).2⟩,⟨p,rows p pP⟩,
        ⟨(e 20).val,ωA _ (e 20).property⟩,⟨q,sq q qQ⟩,⟨i,ωA i (ew i iE)⟩,⟨x,ωA x xω⟩,
        ⟨r,sq r rQ⟩,⟨u,ωA u (ff.bound_l ru).2⟩,⟨v,ωA v (ff.bound_l rv).2⟩]
      let a : Fin 9 → M.Domain := fun l => (vals.get l).val
      refine ⟨a,fun l => (vals.get l).property,(guard a).mpr ⟨pP,jp,⟨e,ep,rfl⟩,qQ,iq,tag,bad⟩,?_⟩
      exact Fin.cases select (Fin.cases rx (Fin.cases ur (Fin.cases vr (fun l => Fin.elim0 l))))
    refine ⟨fun h => uO.mp (uv.mpr (nr_tag_value_unique_l ext ref ff vr h)),fun h => ?_⟩
    exact (uv.mp (uO.mpr h)) ▸ vr
  · intro bits
    apply (not_congr rule).mpr
    rintro ⟨a,_,h,reads⟩
    obtain ⟨_,ap,⟨η,ηp,ηo⟩,qQ,aq,tag,bad⟩ := (guard a).mp h
    have sel : Nr_tag_value_d A k f ts z (a 0) := reads 0
    have xm : Nr_tag_value_d A k f tm (a 4) (a 5) := reads 1
    have rb : Nr_tag_value_d A k f te (a 6) (a 7) := reads 2
    have ob : Nr_tag_value_d A k f th (a 3) (a 8) := reads 3
    have je := nr_tag_value_unique_l ext ref ff sel select
    have pe := ref.function.2.2 j (ref.function.bound_l jp).1 (a 1) (ref.function.bound_l ap).2
      p (ref.function.bound_l jp).2 (je ▸ ap) jp
    have oe : a 2 = (e 20).val := ηo.symm.trans
      (congrArg (fun w : Rt_env ω 23 => (w 20).val) (rt_env_inj_l (pe ▸ ηp) ep))
    have ix := (readH (a 4) (ref.function.bound_l aq).1 (a 5)).mpr xm
    have xq := owned aq ix
    have xw : M.mem (a 5) ω := by
      obtain ⟨_,_,r⟩ := xm
      exact (ff.bound_l r).2
    exact bad ((nr_edge_eq_l ext ref ff g readR xw (e 20).property (oe ▸ tag) rb).trans
      ((iso.member (a 5) (iso.function.bound_l xq).1 (e 20).val (iso.function.bound_l slot).1
        (a 3) (iso.function.bound_l xq).2 O (iso.function.bound_l slot).2 xq slot).trans
        (nr_bit_eq_l ext ref ff bits qQ ob).symm))

end YesMetaZFC.SetTheory.Pmax
