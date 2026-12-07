import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

/-! # 直接将实数图与坍塌的根作比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 校准实数 e 为每个自然数指明代码中的节点，且逐行核对全部前驱。 -/
noncomputable def Kc_nat_rows_d (ω f g b e : M.Domain) : Prop :=
  ∀ n, M.mem n ω → ∀ i, M.mem i ω → Rd_entry_d n i e →
    Kc_bit_d f g b i i ∧ ∀ k, M.mem k ω →
      (Kc_edge_d f g b k i ↔ ∃ m, M.mem m n ∧ Rd_entry_d m k e)

noncomputable def Kc_two_d (ω f g b i j k : M.Domain) : Prop :=
  ∀ l, M.mem l ω → (Kc_edge_d f g b l k ↔ l = i ∨ l = j)

noncomputable def Kc_pair_row_d (ω f g b e n m k : M.Domain) : Prop :=
  ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ Rd_entry_d n i e ∧ Rd_entry_d m j e ∧
    ∃ s, M.mem s ω ∧ ∃ t, M.mem t ω ∧ Kc_two_d ω f g b i i s ∧
      Kc_two_d ω f g b i j t ∧ Kc_two_d ω f g b s t k

noncomputable def Kc_real_rows_d (ω z f g b r e : M.Domain) : Prop :=
  (∀ k, M.mem k ω → Kc_edge_d f g b k z →
    ∃ n, M.mem n ω ∧ ∃ m, M.mem m ω ∧ Rd_entry_d n m r ∧ Kc_pair_row_d ω f g b e n m k) ∧
  (∀ n, M.mem n ω → ∀ m, M.mem m ω → Rd_entry_d n m r →
    ∃ k, M.mem k ω ∧ Kc_edge_d f g b k z ∧ Kc_pair_row_d ω f g b e n m k)

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

include Z in
/-- 通过内部良基归纳，校准实数指向的节点值确实是相应自然数。 -/
theorem kc_nat_value_l {ω z f g b e D T F x : M.Domain} (hw : M.IsOmega ω) (ef : Fn0_d ω ω e)
    (cert : Kc_iso_d ω z f g b D T F x) (rows : Kc_nat_rows_d ω f g b e) {n i a : M.Domain}
    (ni : Rd_entry_d n i e) (ia : Rd_entry_d i a F) : a = n := by
  obtain_dep ⟨R,wf,mems⟩ := wf_membership_l Z ω
  let ρ : Env M 2 := ⟨fun i => [e,F].get i,fun _ => ω⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.forallE (.imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 4)) (Formula.extensionalEq .newest (.bound 2)))))}
  have sat n : φ.denote ρ n ↔ ∀ i a, Rd_entry_d n i e → Rd_entry_d i a F → a = n := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have step n (nw : M.mem n ω) (ih : ∀ m, M.mem m ω → Rd_entry_d m n R → φ.denote ρ m) : φ.denote ρ n := by
    apply (sat n).mpr
    intro i a ni ia
    have r := (rows n nw i (ef.bound_l ni).2 ni).2
    apply Z.1.eq_of_same_members a n
    intro d
    constructor
    · intro da
      obtain_dep ⟨j,jw,jd,ji⟩ := cert.child_l ia da
      obtain_dep ⟨m,mn,mj⟩ := (r j jw).mp ji
      have mw := (ef.bound_l mj).1
      exact ((sat m).mp (ih m mw ((mems m n).mpr ⟨mw,nw,mn⟩)) j d mj jd).symm ▸ mn
    · intro dn
      have dw := hw.transitive kp n nw d dn
      obtain_dep ⟨j,jw,dj⟩ := ef.2.1 d dw
      have ji := (r j jw).mpr ⟨d,dn,dj⟩
      obtain_dep ⟨v,_,jv⟩ := cert.fn_l.2.1 j ((cert.2.1 j jw).mpr ji.1)
      have eq := (sat d).mp (ih d dw ((mems d n).mpr ⟨dw,nw,dn⟩)) j v dj jv
      exact eq ▸ (cert.edge_l jv ia).mp ji
  exact (sat n).mp (wf_rel_ind_l Z wf φ ρ step n (ef.bound_l ni).1) i a ni ia

include Z in
/-- 如果根本身是实数，传递值域包含所有自然数，因而存在实际校准实数。 -/
theorem kc_nat_rows_exists_l {ω z f g b D T F r : M.Domain} (hw : M.IsOmega ω)
    (cert : Kc_iso_d ω z f g b D T F r) (rf : Fn0_d ω ω r) :
    ∃ e, Fn0_d ω ω e ∧ Kc_nat_rows_d ω f g b e ∧ ∀ n i, Rd_entry_d n i e ↔ M.mem n ω ∧ Rd_entry_d i n F := by
  have tr := cert.2.2.2.1
  have rT := (cert.fn_l.bound_l cert.root_l).2
  have nat n (nw : M.mem n ω) : M.mem n T := by
    obtain_dep ⟨j,_,p,pair,pr⟩ := rf.2.1 n nw
    obtain_dep ⟨s,sp,ns⟩ := (kpair_union_l M pair n).mpr (.inl rfl)
    exact tr s (tr p (tr r rT p pr) s sp) n ns
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  have sat n i : φ.denote ρ n i ↔ Rd_entry_d i n F := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨e,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun n nw => (cert.2.2.2.2.2.1 n (nat n nw)).imp fun i hi => (sat n i).mpr hi.2)
    (fun n _ i j a b => cert.inj_l ((sat n i).mp a) ((sat n j).mp b))
    (fun n i _ h => cert.1 i (cert.fn_l.bound_l ((sat n i).mp h)).1)
  have row n i := (read n i).trans (and_congr_right fun _ => sat n i)
  refine ⟨e,fn0_of_function_l kp fn,?_,row⟩
  intro n nw i iw ni
  have iv := ((row n i).mp ni).2
  refine ⟨(cert.2.1 i iw).mp (cert.fn_l.bound_l iv).1,fun k kw => ⟨?_,?_⟩⟩
  · intro ki
    obtain_dep ⟨m,_,km⟩ := cert.fn_l.2.1 k ((cert.2.1 k kw).mpr ki.1)
    have mn := (cert.edge_l km iv).mp ki
    exact ⟨m,mn,(row m k).mpr ⟨hw.transitive kp n nw m mn,km⟩⟩
  · rintro ⟨m,mn,mk⟩
    exact (cert.edge_l ((row m k).mp mk).2 iv).mpr mn

include Z in
private theorem kc_two_l {ω z f g b D T F x i j k a c p : M.Domain}
    (cert : Kc_iso_d ω z f g b D T F x) (ia : Rd_entry_d i a F) (jc : Rd_entry_d j c F)
    (kp₀ : Rd_entry_d k p F) : Kc_two_d ω f g b i j k ↔ Pair_d M p a c := by
  have fn := fn0_function_l kp cert.fn_l
  constructor
  · intro h d
    refine ⟨?_,?_⟩
    · intro dp
      obtain_dep ⟨l,lw,ld,lk⟩ := cert.child_l kp₀ dp
      rcases (h l lw).mp lk with rfl | rfl
      · exact .inl (fn.1.2 _ d a ld ia)
      · exact .inr (fn.1.2 _ d c ld jc)
    · rintro (rfl | rfl)
      · exact (cert.edge_l ia kp₀).mp ((h i (cert.1 i (cert.fn_l.bound_l ia).1)).mpr (.inl rfl))
      · exact (cert.edge_l jc kp₀).mp ((h j (cert.1 j (cert.fn_l.bound_l jc).1)).mpr (.inr rfl))
  · intro h l lw
    refine ⟨?_,?_⟩
    · intro lk
      obtain_dep ⟨d,_,ld⟩ := cert.fn_l.2.1 l ((cert.2.1 l lw).mpr lk.1)
      rcases (h d).mp ((cert.edge_l ld kp₀).mp lk) with rfl | rfl
      · exact .inl (cert.inj_l ld ia)
      · exact .inr (cert.inj_l ld jc)
    · rintro (rfl | rfl)
      · exact (cert.edge_l ia kp₀).mpr ((h a).mpr (.inl rfl))
      · exact (cert.edge_l jc kp₀).mpr ((h c).mpr (.inr rfl))

include Z in
/-- 配对节点的三行判据对应实际 Kuratowski 对，包括退化的单点情形。 -/
theorem kc_pair_row_l {ω z f g b e D T F x n m k p : M.Domain} (hw : M.IsOmega ω)
    (ef : Fn0_d ω ω e) (cert : Kc_iso_d ω z f g b D T F x) (rows : Kc_nat_rows_d ω f g b e)
    (nw : M.mem n ω) (mw : M.mem m ω) (kp₀ : Rd_entry_d k p F) :
    Kc_pair_row_d ω f g b e n m k ↔ KPair_d M p n m := by
  have val {q i} (qi : Rd_entry_d q i e) : Rd_entry_d i q F := by
    obtain_dep ⟨qw,iw⟩ := ef.bound_l qi
    obtain_dep ⟨a,_,ia⟩ := cert.fn_l.2.1 i ((cert.2.1 i iw).mpr (rows q qw i iw qi).1)
    have eq := kc_nat_value_l Z hw ef cert rows qi ia
    exact eq ▸ ia
  constructor
  · rintro ⟨i,iw,j,_,ni,mj,s,sw,t,tw,is,jt,st⟩
    have es := (is i iw).mpr (.inl rfl)
    have et := (jt i iw).mpr (.inl rfl)
    obtain_dep ⟨a,_,sa⟩ := cert.fn_l.2.1 s ((cert.2.1 s sw).mpr es.2.1)
    obtain_dep ⟨c,_,tc⟩ := cert.fn_l.2.1 t ((cert.2.1 t tw).mpr et.2.1)
    have A := (kc_two_l Z cert (val ni) (val ni) sa).mp is
    exact ⟨a,c,fun d => (A d).trans ⟨fun h => h.elim id id,Or.inl⟩,
      (kc_two_l Z cert (val ni) (val mj) tc).mp jt,(kc_two_l Z cert sa tc kp₀).mp st⟩
  · rintro ⟨a,c,an,ac,pac⟩
    obtain_dep ⟨i,iw,ni⟩ := ef.2.1 n nw
    obtain_dep ⟨j,jw,mj⟩ := ef.2.1 m mw
    obtain_dep ⟨s,sw,sa,_⟩ := cert.child_l kp₀ ((pac a).mpr (.inl rfl))
    obtain_dep ⟨t,tw,tc,_⟩ := cert.child_l kp₀ ((pac c).mpr (.inr rfl))
    exact_pack ⟨i,iw,j,jw,ni,mj,s,sw,t,tw,
      (kc_two_l Z cert (val ni) (val ni) sa).mpr (fun d => (an d).trans ⟨Or.inl,fun h => h.elim id id⟩),
      (kc_two_l Z cert (val ni) (val mj) tc).mpr ac,(kc_two_l Z cert sa tc kp₀).mpr pac⟩

include Z in
/-- 比较判据的两个方向分别覆盖坍塌根的全部元素和实数图的全部条目。 -/
theorem kc_real_rows_l {ω z f g b e D T F x r : M.Domain} (hw : M.IsOmega ω)
    (ef : Fn0_d ω ω e) (rf : Fn0_d ω ω r) (cert : Kc_iso_d ω z f g b D T F x)
    (rows : Kc_nat_rows_d ω f g b e) : Kc_real_rows_d ω z f g b r e ↔ x = r := by
  constructor
  · intro h
    apply Z.1.eq_of_same_members x r
    intro p
    constructor
    · intro px
      obtain_dep ⟨k,kw,kp₀,kz⟩ := cert.child_l cert.root_l px
      obtain_dep ⟨n,nw,m,mw,ent,row⟩ := h.1 k kw kz
      obtain_dep ⟨q,qn,qr⟩ := ent
      exact (kpair_unique_l M Z.1 qn ((kc_pair_row_l Z hw ef cert rows nw mw kp₀).mp row)) ▸ qr
    · intro pr
      obtain_dep ⟨n,nw,m,mw,pair⟩ := rf.1 p pr
      obtain_dep ⟨k,kw,kz,row⟩ := h.2 n nw m mw ⟨p,pair,pr⟩
      obtain_dep ⟨q,_,kq⟩ := cert.fn_l.2.1 k ((cert.2.1 k kw).mpr kz.1)
      exact (kpair_unique_l M Z.1 ((kc_pair_row_l Z hw ef cert rows nw mw kq).mp row) pair) ▸
        (cert.edge_l kq cert.root_l).mp kz
  · rintro rfl
    constructor
    · intro k kw kz
      obtain_dep ⟨p,_,kp₀⟩ := cert.fn_l.2.1 k ((cert.2.1 k kw).mpr kz.1)
      have pr := (cert.edge_l kp₀ cert.root_l).mp kz
      obtain_dep ⟨n,nw,m,mw,pair⟩ := rf.1 p pr
      exact_pack ⟨n,nw,m,mw,⟨p,pair,pr⟩,(kc_pair_row_l Z hw ef cert rows nw mw kp₀).mpr pair⟩
    · rintro n nw m mw ⟨p,pair,pr⟩
      obtain_dep ⟨k,kw,kp₀,kz⟩ := cert.child_l cert.root_l pr
      exact ⟨k,kw,kz,(kc_pair_row_l Z hw ef cert rows nw mw kp₀).mpr pair⟩

end YesMetaZFC.SetTheory.Pmax
