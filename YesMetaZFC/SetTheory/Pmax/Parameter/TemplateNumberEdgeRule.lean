import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberGraph
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberProgram

section _merged_0_TemplateNumberQuery
/-! # 实际编号边的有限读数判据 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Kq_sample_d / kq_sample_m (ω V H o a k) in M using (Extensional M) :=
  ⟪(∃ b ∈ ω, Kq_address_d(V,H,a,k,b)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,o) ∧ ∀ i ∈ ω, ∀ b ∈ ω, ¬ Kq_address_d(V,H,a,i,b))⟫

set_predicate Kq_expected_d / kq_expected_m (ω V H G F a b d) in M :=
  ⟪Kq_old_link_d(V,H,a,b) ∨ ∃ p ∈ G, ∃ f ∈ F, ∃ i ∈ ω, ∃ v ∈ ω,
    kpair0_sat_l(p,b,f) ∧ Kq_address_d(V,H,a,i,v) ∧ rd_entry0_sat_l(d,v,f)⟫

theorem kq_sample_delta_l {n} (ω V H o a k : Term n) : (kq_sample_m ω V H o a k).IsDelta0 :=
  .disj (.existsMem _ (kq_address_delta_l ..))
    (.conj (.atom ..) (.forallMem _ (.forallMem _ (.neg (kq_address_delta_l ..)))))

theorem kq_expected_delta_l {n} (ω V H G F a b d : Term n) : (kq_expected_m ω V H G F a b d).IsDelta0 :=
  .disj (kq_old_link_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kq_address_delta_l ..) (rd_entry0_delta_l ..)))))))

omit Z in
theorem kq_sample_exists_l {ω V H o a : M.Domain} (ow : M.mem o ω) :
    ∃ k, M.mem k ω ∧ Kq_sample_d ω V H o a k := by
  rcases Classical.em (∃ i, M.mem i ω ∧ ∃ b, M.mem b ω ∧ Kq_address_d V H a i b) with
    ⟨i,iw,h⟩ | h
  · exact ⟨i,iw,.inl h⟩
  · exact ⟨o,ow,.inr ⟨rfl,fun i iw b bw bad => h ⟨i,iw,b,bw,bad⟩⟩⟩

theorem kq_sample_eq_l {ω V H o a k i b : M.Domain}
    (fn : M.IsSetFunction I H) (sample : Kq_sample_d ω V H o a k)
    (iw : M.mem i ω) (bw : M.mem b ω) (h : Kq_address_d V H a i b) : k = i := by
  rcases sample with ⟨d,dw,p,pV,ap,pd⟩ | ⟨_,no⟩
  · obtain_dep ⟨q,qV,aq,qb⟩ := h
    exact (kpair_injective_l M (fn.2 a p q ap aq ▸ pd) qb).1
  · exact (no i iw b bw h).elim

/-- 槽图的有限列表作为实际集合，给每个参数编号绑定同一张逐项读图。 -/
theorem kq_query_tables_l {ω N : M.Domain} (hw : M.IsOmega ω) (digits : Npair_d I ω N)
    {n : Nat} (t : Fin n → M.Domain) :
    ∃ G F, ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
      (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
      ∃ f : Fin n → E.Domain, (∀ i, E.mem (f i) (e F)) ∧
        (∀ b g, (∃ p, E.mem p (e G) ∧ KPair_d E p b g) ↔ ∃ i, b = e (t i) ∧ g = f i) ∧
        ∀ (w : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) w x →
          ∀ i, Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (f i) x (w i) := by
  have maps (i : Fin n) : ∃ f, ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain),
      Function.Injective e → (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
      ∀ (w : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) w x →
        Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e f) x (w i) := by
    obtain_dep ⟨f,_,read⟩ := kq_slot_l Z digits i
    exact ⟨f,read⟩
  obtain_dep ⟨l,read⟩ := Classical.axiomOfChoice maps
  obtain_dep ⟨q,code⟩ := Classical.axiomOfChoice (fun i : Fin n => (I).total (t i) (l i))
  obtain_dep ⟨G,_,g⟩ := ZF.finite_params_l I Z hw q
  obtain_dep ⟨F,_,f⟩ := ZF.finite_params_l I Z hw l
  refine ⟨G,F,fun E ZE e ei ef => ⟨e ∘ l,fun i =>
    (image_member_l e ei ef).mpr ((f _).mpr ⟨i,rfl⟩),?_,fun w x raw i => read i E ZE e ei ef w x raw⟩⟩
  intro b k
  constructor
  · rintro ⟨p,hp,bk⟩
    obtain ⟨p₀,pG,rfl⟩ := (ef G p).mp hp
    obtain_dep ⟨i,eq⟩ := (g p₀).mp pG
    subst p₀
    obtain_dep ⟨eb,ek⟩ := kpair_injective_l E bk (image_kpair_l e ef (code i))
    exact ⟨i,eb,ek⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨e (q i),(image_member_l e ei ef).mpr ((g _).mpr ⟨i,rfl⟩),image_kpair_l e ef (code i)⟩

/-- 每条边统一读取指定位置。旧边不依赖该字母，槽边从两张实际表读取。 -/
theorem kq_expected_read_l {ω V H G F x a b k d o : M.Domain} {n : Nat}
    {t r f : Fin n → M.Domain}
    (fn : M.IsSetFunction I H) (fx : Fn0_d ω ω x) (fr : ∀ i, Fn0_d ω ω (r i))
    (frc : ∀ i, Fseq_recode_d I (f i) x (r i))
    (fin : ∀ i, M.mem (f i) F)
    (chart : ∀ b g, (∃ p, M.mem p G ∧ KPair_d M p b g) ↔ ∃ i, b = t i ∧ g = f i)
    (sample : Kq_sample_d ω V H o a k) (kd : Rd_entry_d k d x) :
    Kq_expected_d ω V H G F a b d ↔
      Kq_old_link_d V H a b ∨ ∃ i, b = t i ∧ Kq_slot_link_d V H (r i) a := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨p,pG,g,gF,j,jw,y,yw,pbg,aj,dy⟩
    obtain ⟨i,bi,rfl⟩ := (chart b g).mp ⟨p,pG,pbg⟩
    have eq := kq_sample_eq_l Z fn sample jw yw aj
    subst j
    exact ⟨i,bi,(kq_slot_link_read_l Z (fr i) fx (frc i)).mpr
      ⟨k,y,d,jw,yw,(fx.bound_l kd).2,aj,kd,dy⟩⟩
  · rintro ⟨i,bi,h⟩
    obtain_dep ⟨p,pG,pf⟩ := (chart b (f i)).mpr ⟨i,bi,rfl⟩
    obtain_dep ⟨j,y,u,jw,yw,_,aj,ju,uy⟩ := (kq_slot_link_read_l Z (fr i) fx (frc i)).mp h
    have eq := kq_sample_eq_l Z fn sample jw yw aj
    subst j
    have eq := (fn0_function_l K fx).1.2 k u d ju kd
    exact_pack ⟨p,pG,f i,fin i,k,jw,y,yw,pf,aj,eq ▸ uy⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplateNumberQuery

section _merged_1_TemplateNumberBits
/-! # 数字证书的载体列及根位核验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Kq_domain_fail_d / kq_domain_fail_m (A H t D one a j b) in M using (Extensional M) :=
  ⟪Nr_tag_coord_d(A,H,t,a,j) ∧ ¬ (Formula.satisfies_extensionalEq_iff_eq(b,one) ↔ a ∈ D)⟫

set_predicate Kq_root_fail_d / kq_root_fail_m (A H t q one j b) in M using (Extensional M) :=
  ⟪Nr_tag_coord_d(A,H,t,q,j) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b,one)⟫

noncomputable def kq_domain_rule_m (ω A H t D one : M.Domain) : Af_rule M where
  arity := 3
  parameters := 5
  carrier := ω
  args := fun i => [A,H,t,D,one].get i
  guard := kq_domain_fail_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 0) (.bound 1) (.bound 2)
  closed := by apply kq_domain_fail_m_freeClosed <;> rfl
  bounded := .conj (nr_tag_coord_delta_l ..) (.neg (.iff (.atom ..) (.mem ..)))
  queries := [(1,2)]

noncomputable def kq_root_rule_m (ω A H t q one : M.Domain) : Af_rule M where
  arity := 2
  parameters := 5
  carrier := ω
  args := fun i => [A,H,t,q,one].get i
  guard := kq_root_fail_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 0) (.bound 1)
  closed := by apply kq_root_fail_m_freeClosed <;> rfl
  bounded := .conj (nr_tag_coord_delta_l ..) (.neg (.atom ..))
  queries := [(0,1)]

theorem kq_domain_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (ω A H t D one : M.Domain) :
    (kq_domain_rule_m ω A H t D one).image_m e = kq_domain_rule_m (e ω) (e A) (e H) (e t) (e D) (e one) := by
  have args : e ∘ (fun i : Fin 5 => [A,H,t,D,one].get i) = fun i => [e A,e H,e t,e D,e one].get i :=
    funext fun i => nr_list_arg_image_l e [A,H,t,D,one] i
  simp only [Af_rule.image_m,kq_domain_rule_m,args]
  rfl

theorem kq_root_rule_image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (ω A H t q one : M.Domain) :
    (kq_root_rule_m ω A H t q one).image_m e = kq_root_rule_m (e ω) (e A) (e H) (e t) (e q) (e one) := by
  have args : e ∘ (fun i : Fin 5 => [A,H,t,q,one].get i) = fun i => [e A,e H,e t,e q,e one].get i :=
    funext fun i => nr_list_arg_image_l e [A,H,t,q,one] i
  simp only [Af_rule.image_m,kq_root_rule_m,args]
  rfl

include Z in
/-- 固定标签的每个合法键都有真实读数；它与一号值的等式等价于真值位。 -/
theorem kq_tag_read_l {ω A H E S t q f one : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (key : ∀ r, KPair_d M r t q → M.mem r A) :
    ∃ j b, M.mem j ω ∧ M.mem b ω ∧ Nr_tag_coord_d A H t q j ∧ Rd_entry_d j b f ∧
      (b = one ↔ Nr_tag_value_d A H f t q one) := by
  obtain_dep ⟨b,j,c,jb⟩ := nr_tag_value_exists_l (I).total num iso ff key
  obtain_dep ⟨jw,bw⟩ := ff.bound_l jb
  exact_pack ⟨j,b,jw,bw,c,jb,⟨fun h => ⟨j,c,h ▸ jb⟩,fun h => nr_tag_value_unique_l Z.1 iso ff ⟨j,c,jb⟩ h⟩⟩

include Z in
theorem kq_domain_rule_test_l {ω A H t D f one E S : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (keys : ∀ a r, M.mem a ω → KPair_d M r t a → M.mem r A) :
    ¬ (kq_domain_rule_m ω A H t D one).reject_d f ↔ Nr_bits_read_d A H f one ω t D := by
  have read (v : Fin 3 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases v (fun i : Fin 5 => [A,H,t,D,one].get i),fun _ => ω⟩ : Env M (3+5))
        (kq_domain_rule_m ω A H t D one).guard ↔ Kq_domain_fail_d A H t D one (v 0) (v 1) (v 2) :=
    kq_domain_fail_sat_l Z.1 ..
  constructor
  · intro no a aw
    obtain_dep ⟨j,b,jw,bw,c,jb,e⟩ := kq_tag_read_l Z num iso ff (keys a · aw)
    have pass : b = one ↔ M.mem a D := Classical.byContradiction fun h =>
      no ⟨fun i : Fin 3 => [a,j,b].get i,Fin.cases aw (Fin.cases jw (Fin.cases bw (fun i => Fin.elim0 i))),
        (read _).mpr ⟨c,h⟩,fun p hp => by
          obtain rfl := List.mem_singleton.mp hp
          exact jb⟩
    exact e.symm.trans pass
  · intro pass
    rintro ⟨v,hv,h,entries⟩
    obtain_dep ⟨c,no⟩ := (read v).mp h
    have hit : Nr_tag_value_d A H f t (v (0 : Fin 3)) (v (2 : Fin 3)) :=
      ⟨v (1 : Fin 3),c,entries _ (.head _)⟩
    exact no ((Iff.intro (fun e => e ▸ hit) (fun h => nr_tag_value_unique_l Z.1 iso ff hit h)).trans
      (pass _ (hv (0 : Fin 3))))

include Z in
theorem kq_root_rule_test_l {ω A H t q f one E S : M.Domain}
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S A H) (ff : Fn0_d ω ω f)
    (key : ∀ r, KPair_d M r t q → M.mem r A) :
    ¬ (kq_root_rule_m ω A H t q one).reject_d f ↔ Nr_tag_value_d A H f t q one := by
  have read (v : Fin 2 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases v (fun i : Fin 5 => [A,H,t,q,one].get i),fun _ => ω⟩ : Env M (2+5))
        (kq_root_rule_m ω A H t q one).guard ↔ Kq_root_fail_d A H t q one (v 0) (v 1) :=
    kq_root_fail_sat_l Z.1 ..
  constructor
  · intro no
    obtain_dep ⟨j,b,jw,bw,c,jb,e⟩ := kq_tag_read_l Z num iso ff key
    refine e.mp (Classical.byContradiction fun h => no ⟨fun i : Fin 2 => [j,b].get i,
      Fin.cases jw (Fin.cases bw (fun i => Fin.elim0 i)),(read _).mpr ⟨c,h⟩,fun p hp => ?_⟩)
    obtain rfl := List.mem_singleton.mp hp
    exact jb
  · intro yes
    rintro ⟨v,_,h,entries⟩
    obtain_dep ⟨c,no⟩ := (read v).mp h
    exact no (nr_tag_value_unique_l Z.1 iso ff ⟨v (0 : Fin 2),c,entries _ (.head _)⟩ yes)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateNumberBits

section _merged_2_TemplateNumberEdgeRule
/-! # 同一边检查分别读取输入字母与实际证书字母 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Kq_edge_key_d / kq_edge_key_m (V H t a b j) in M :=
  ⟪∃ q ∈ V, kpair0_sat_l(q,a,b) ∧ Nr_tag_coord_d(V,H,t,q,j)⟫

set_predicate Kq_edge_fail_d / kq_edge_fail_m (ω D V H G F L N t o one a b i u j v) in M using (Extensional M) :=
  ⟪a ∈ D ∧ b ∈ D ∧ Kq_sample_d(ω,V,H,o,a,i) ∧ Kq_edge_key_d(V,H,t,a,b,j) ∧
    ∃ d ∈ ω, ∃ x ∈ ω, ∃ y ∈ ω, ∃ s ∈ ω,
      Kq_pair_d(L,N,d,x,u) ∧ Kq_pair_d(L,N,y,s,v) ∧
        ¬ (Formula.satisfies_extensionalEq_iff_eq(s,one) ↔ Kq_expected_d(ω,V,H,G,F,a,b,d))⟫

/-- 一个失败只读两个配对字母。第一个读取输入，第二个读取证书的边位。 -/
noncomputable def kq_edge_rule_m (ω D V H G F L N t o one : M.Domain) : Af_rule M where
  arity := 6
  parameters := 11
  carrier := ω
  args := fun i => [ω,D,V,H,G,F,L,N,t,o,one].get i
  guard := kq_edge_fail_m (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
    (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  closed := by apply kq_edge_fail_m_freeClosed <;> rfl
  bounded := by
    refine .conj (.mem ..) (.conj (.mem ..) (.conj (kq_sample_delta_l ..)
      (.conj (.existsMem _ (.conj (kpair0_delta_l ..) (nr_tag_coord_delta_l ..))) ?_)))
    exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kq_pair_delta_l ..)
      (.conj (kq_pair_delta_l ..) (.neg (.iff (.atom ..) (kq_expected_delta_l ..))))))))
  queries := [(2,3),(4,5)]

theorem kq_edge_rule_image_l {E : Structure.{v}} (e : M.Domain → E.Domain) (ω D V H G F L N t o one : M.Domain) :
    (kq_edge_rule_m ω D V H G F L N t o one).image_m e =
      kq_edge_rule_m (e ω) (e D) (e V) (e H) (e G) (e F) (e L) (e N) (e t) (e o) (e one) := by
  have args : e ∘ (fun i : Fin 11 => [ω,D,V,H,G,F,L,N,t,o,one].get i) =
      fun i => [e ω,e D,e V,e H,e G,e F,e L,e N,e t,e o,e one].get i :=
    funext fun i => nr_list_arg_image_l e [ω,D,V,H,G,F,L,N,t,o,one] i
  simp only [Af_rule.image_m,kq_edge_rule_m,args]
  rfl

theorem kq_edge_rule_test_l {ω D V H G F L N t o one E S x f p : M.Domain}
    (sub : M.MemberSubset D ω)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (num : M.MemberSubset E ω) (iso : Wc_iso_d E S V H)
    (keys : ∀ a b q r, M.mem a ω → M.mem b ω → KPair_d M q a b → KPair_d M r t q → M.mem q V ∧ M.mem r V)
    (fx : Fn0_d ω ω x) (ff : Fn0_d ω ω f) (rp : Rp_d I N x f p) :
    ¬ (kq_edge_rule_m ω D V H G F L N t o one).reject_d p ↔
      ∀ a b, M.mem a D → M.mem b D → ∀ q, KPair_d M q a b →
        ∀ i d, Kq_sample_d ω V H o a i → Rd_entry_d i d x →
          (Nr_tag_value_d V H f t q one ↔ Kq_expected_d ω V H G F a b d) := by
  have read (w : Fin 6 → M.Domain) :
      Formula.satisfies (⟨Fin.addCases w (fun i : Fin 11 => [ω,D,V,H,G,F,L,N,t,o,one].get i),fun _ => ω⟩ : Env M (6+11))
        (kq_edge_rule_m ω D V H G F L N t o one).guard ↔
      Kq_edge_fail_d ω D V H G F L N t o one (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) :=
    kq_edge_fail_sat_l Z.1 ..
  have digit a b d := kq_digit_iff_l Z (a := a) (b := b) (d := d) prod digits
  constructor
  · intro no a b aD bD q qab i d ai id
    have iw := (fx.bound_l id).1
    obtain_dep ⟨v,vw,iv⟩ := ff.2.1 i iw
    obtain_dep ⟨u,uw,du⟩ := np_total_l I digits (fx.bound_l id).2 vw
    have iu := (rp.2 i u).mpr ⟨d,v,id,iv,du⟩
    obtain_dep ⟨r,tr⟩ := (I).total t q
    have qV := (keys a b q r (sub a aD) (sub b bD) qab tr).1
    obtain_dep ⟨j,s,jw,sw,c,js,se⟩ := kq_tag_read_l Z num iso ff (fun r h =>
      (keys a b q r (sub a aD) (sub b bD) qab h).2)
    obtain_dep ⟨y,yw,jy⟩ := fx.2.1 j jw
    obtain_dep ⟨w,ww,yws⟩ := np_total_l I digits yw sw
    have jw₀ := (rp.2 j w).mpr ⟨y,s,jy,js,yws⟩
    refine se.symm.trans (Classical.byContradiction fun bad => no ?_)
    let a₀ : Fin 6 → M.Domain := fun k => [a,b,i,u,j,w].get k
    have live : ∀ k, M.mem (a₀ k) ω :=
      Fin.cases (sub a aD) (Fin.cases (sub b bD) (Fin.cases iw (Fin.cases uw (Fin.cases jw
        (Fin.cases ww (fun k => Fin.elim0 k))))))
    refine ⟨a₀,live,(read a₀).mpr ⟨aD,bD,ai,⟨q,qV,qab,c⟩,d,(fx.bound_l id).2,v,vw,y,yw,s,sw,
      (digit d v u).mpr du,(digit y s w).mpr yws,bad⟩,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact iu
    · obtain rfl := List.mem_singleton.mp hp
      exact jw₀
  · intro agree
    rintro ⟨a₀,_,bad,entries⟩
    let w : Fin 6 → M.Domain := a₀
    obtain_dep ⟨aD,bD,ai,⟨q,_,qab,c⟩,d,_,v,_,y,_,s,_,du,ys,no⟩ := (read w).mp bad
    have iu := entries (show Fin 6 × Fin 6 from (2,3)) (.head _)
    have jw := entries (show Fin 6 × Fin 6 from (4,5)) (.tail _ (.head _))
    obtain_dep ⟨d₀,v₀,id,iv,pair⟩ := (rp.2 (w 2) (w 3)).mp iu
    have ed := (np_injective_l I digits pair ((digit d v (w 3)).mp du)).1
    obtain_dep ⟨y₀,s₀,jy,js,pair⟩ := (rp.2 (w 4) (w 5)).mp jw
    have es := (np_injective_l I digits pair ((digit y s (w 5)).mp ys)).2
    have hit : Nr_tag_value_d V H f t q s := ⟨w 4,c,es ▸ js⟩
    have one : s = one ↔ Nr_tag_value_d V H f t q one :=
      ⟨fun e => e ▸ hit,fun h => nr_tag_value_unique_l Z.1 iso ff hit h⟩
    exact no (one.trans (agree (w 0) (w 1) aD bD q qab (w 2) d ai (ed ▸ id)))

end YesMetaZFC.SetTheory.Pmax
end _merged_2_TemplateNumberEdgeRule
