import YesMetaZFC.Model.SetTheory.Relations.NumericExistentialRule
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 把不同标签的实际列装成一个全长实数 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

structure Nr_column (M : Structure.{u}) where
  tag : M.Domain
  source : M.Domain
  graph : M.Domain

private theorem nr_column_tag_l {cs : List (Nr_column M)} (h : (cs.map Nr_column.tag).Nodup)
    {c d : Nr_column M} (hc : c ∈ cs) (hd : d ∈ cs) (eq : c.tag = d.tag) : c = d := by
  induction cs with
  | nil => exact (List.not_mem_nil hc).elim
  | cons b cs ih =>
    obtain_dep ⟨hn,hs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hc with headC | tailC
    · subst c
      rcases List.mem_cons.mp hd with headD | tailD
      · exact headD.symm
      · exact (hn (List.mem_map.mpr ⟨d,tailD,eq.symm⟩)).elim
    · rcases List.mem_cons.mp hd with headD | tailD
      · subst d
        exact (hn (List.mem_map.mpr ⟨c,tailC,eq⟩)).elim
      · exact ih hs tailC tailD

private set_predicate Nr_col_row_d / nr_col_row_m (A ω t C G T p) in M :=
  ⟪p ∈ T ∨ ∃ a ∈ A, ∃ x ∈ ω, kpair0_sat_l(p,a,x) ∧
    ∃ q ∈ C, kpair0_sat_l(a,t,q) ∧ rd_entry0_sat_l(q,x,G)⟫

private theorem nr_columns_graph_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A P : M.Domain}
    (prod : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (cs : List (Nr_column M)) :
    ∃ T, M.MemberSubset T P ∧ ∀ a x, Rd_entry_d a x T ↔
      M.mem a A ∧ M.mem x ω ∧
      ∃ c ∈ cs, ∃ q, M.mem q c.source ∧ KPair_d M a c.tag q ∧ Rd_entry_d q x c.graph := by
  induction cs with
  | nil =>
    let ρ : Env M 0 := ⟨Fin.elim0,fun _ => A⟩
    let φ : Delta0UnarySchema 0 := {code := .falsum,delta0 := .falsum}
    obtain_dep ⟨T,hT⟩ := sep φ ρ P
    have false p (h : M.mem p T) : False := ((hT p).mp h).2
    exact ⟨T,fun p h => (false p h).elim,fun a x => ⟨fun ⟨p,_,h⟩ => (false p h).elim,
      fun ⟨_,_,c,hc,_⟩ => (List.not_mem_nil hc).elim⟩⟩
  | cons c cs ih =>
    obtain_dep ⟨T,sub,entry⟩ := ih
    let ρ : Env M 6 := ⟨fun i => [A,ω,c.tag,c.source,c.graph,T].get i,fun _ => A⟩
    let φ : Delta0UnarySchema 6 := {
      code := closedₛ nr_col_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
      delta0 := deltaₛ .disj (.mem ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
        (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))) }
    obtain_dep ⟨U,hU⟩ := sep φ ρ P
    have row p : M.mem p U ↔ Nr_col_row_d A ω c.tag c.source c.graph T p := by
      refine (hU p).trans ((and_congr_right fun _ =>
        readₛ nr_col_row_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest).trans ?_)
      exact ⟨And.right,fun h => ⟨h.elim (sub p) (fun ⟨a,aA,x,xw,k,_⟩ => (prod p).mpr ⟨a,aA,x,xw,k⟩),h⟩⟩
    refine ⟨U,fun p hp => ((hU p).mp hp).1,fun a x => ⟨?_,?_⟩⟩
    · rintro ⟨p,code,hp⟩
      rcases (row p).mp hp with old | ⟨b,bA,y,yw,k,q,qC,cq,qy⟩
      · obtain_dep ⟨aA,xw,d,hd,rest⟩ := (entry a x).mp ⟨p,code,old⟩
        exact ⟨aA,xw,d,.tail _ hd,rest⟩
      · obtain ⟨rfl,rfl⟩ := kpair_injective_l M code k
        exact_pack ⟨bA,yw,c,.head _,q,qC,cq,qy⟩
    · rintro ⟨aA,xw,d,hd,q,qC,cq,qv⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · obtain_dep ⟨p,code⟩ := pair a x
        exact ⟨p,code,(row p).mpr (.inr ⟨a,aA,x,xw,code,q,qC,cq,qv⟩)⟩
      · obtain_dep ⟨p,code,hp⟩ := (entry a x).mpr ⟨aA,xw,d,hd,q,qC,cq,qv⟩
        exact ⟨p,code,(row p).mpr (.inl hp)⟩

/-- 不同的标签使各列的键互不冲突。在旧矩形中装配后，用共同副本编号，
    所有原列逐键精确读回。 -/
theorem nr_columns_pack_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z A E S k P Q : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (prodA : ∀ p, M.mem p P ↔ ∃ a, M.mem a A ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x)
    (prodω : ∀ p, M.mem p Q ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x ω ∧ KPair_d M p i x)
    (cs : List (Nr_column M)) (unique : (cs.map Nr_column.tag).Nodup)
    (fn : ∀ c ∈ cs, Fn0_d c.source ω c.graph)
    (keys : ∀ c ∈ cs, ∀ q p, M.mem q c.source → KPair_d M p c.tag q → M.mem p A) :
    ∃ f, Fn0_d ω ω f ∧ ∀ c ∈ cs, ∀ q, M.mem q c.source → ∀ x,
      (Nr_tag_value_d A k f c.tag q x ↔ Rd_entry_d q x c.graph) := by
  obtain_dep ⟨T,_,row⟩ := nr_columns_graph_l ext sep pair prodA cs
  obtain_dep ⟨V,v,choose⟩ := an_witness_l ext sep pair ord zw prodA (R := T)
  have value c (hc : c ∈ cs) q (qC : M.mem q c.source) p (code : KPair_d M p c.tag q) x
      (px : Rd_entry_d p x V) : Rd_entry_d q x c.graph := by
    obtain_dep ⟨y,yw,qy⟩ := (fn c hc).2.1 q qC
    have py := (row p y).mpr ⟨keys c hc q p qC code,yw,c,hc,q,qC,code,qy⟩
    obtain_dep ⟨_,_,d,hd,r,_,dr,rx⟩ := (row p x).mp (choose p x px ⟨y,yw,py⟩)
    obtain_dep ⟨eq,qeq⟩ := kpair_injective_l M code dr
    have e := nr_column_tag_l unique hc hd eq
    subst d r
    exact rx
  obtain_dep ⟨f,ff,read⟩ := nr_pack_l ext sep pair ord zw ew ref v prodω
  refine ⟨f,ff,fun c hc q qC x => ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨p,pA,code,ip⟩,ix⟩
    exact value c hc q qC p code x ((read i p x pA ip).mpr ix)
  · intro qx
    obtain_dep ⟨p,code⟩ := pair c.tag q
    have pA := keys c hc q p qC code
    obtain_dep ⟨i,_,ip⟩ := ref.onto p pA
    obtain_dep ⟨y,yw,py⟩ := v.2.1 p pA
    have qy := value c hc q qC p code y py
    have eq := (fn c hc).2.2 q qC y yw x ((fn c hc).bound_l qx).2 qy qx
    exact ⟨i,⟨p,pA,code,ip⟩,(read i p x pA ip).mp (eq ▸ py)⟩

variable (ext : Extensional M) in
private set_predicate Nr_bit_pair_d / nr_bit_pair_m (C ω T zero one p) in M using ext :=
  ⟪∃ a ∈ C, ∃ x ∈ ω, kpair0_sat_l(p,a,x) ∧
    ((a ∈ T ∧ Formula.satisfies_extensionalEq_iff_eq(x,one)) ∨
      (¬ a ∈ T ∧ Formula.satisfies_extensionalEq_iff_eq(x,zero)))⟫

/-- 真假集合变成实际数字列，所有非真行填零。 -/
theorem nr_bit_values_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω C P T zero one : M.Domain} (zw : M.mem zero ω) (ow : M.mem one ω) (ne : zero ≠ one)
    (prod : ∀ p, M.mem p P ↔ ∃ a, M.mem a C ∧ ∃ x, M.mem x ω ∧ KPair_d M p a x) :
    ∃ F, Fn0_d C ω F ∧ ∀ a, M.mem a C → (Rd_entry_d a one F ↔ M.mem a T) := by
  classical
  let ρ : Env M 5 := ⟨fun i => [C,ω,T,zero,one].get i,fun _ => C⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ nr_bit_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.atom ..))))) }
  obtain_dep ⟨F,hF⟩ := sep φ ρ P
  have row p : M.mem p F ↔ Nr_bit_pair_d C ω T zero one p := by
    refine (hF p).trans ((and_congr_right fun _ =>
      nr_bit_pair_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(prod p).mpr (h.elim fun a ⟨aC,x,xw,c,_⟩ => ⟨a,aC,x,xw,c⟩),h⟩⟩
  have entry a x : Rd_entry_d a x F ↔ M.mem a C ∧
      ((M.mem a T ∧ x = one) ∨ (¬ M.mem a T ∧ x = zero)) := by
    constructor
    · rintro ⟨p,c,hp⟩
      obtain_dep ⟨b,bC,y,_,d,h⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
      exact ⟨bC,h⟩
    · rintro ⟨aC,h⟩
      obtain_dep ⟨p,c⟩ := pair a x
      have xw := h.elim (fun e => e.2.symm ▸ ow) (fun e => e.2.symm ▸ zw)
      exact ⟨p,c,(row p).mpr ⟨a,aC,x,xw,c,h⟩⟩
  refine ⟨F,⟨fun p hp => (prod p).mp ((hF p).mp hp).1,?_,?_⟩,fun a ac => ?_⟩
  · intro a ac
    by_cases atT : M.mem a T
    · exact ⟨one,ow,(entry a one).mpr ⟨ac,.inl ⟨atT,rfl⟩⟩⟩
    · exact ⟨zero,zw,(entry a zero).mpr ⟨ac,.inr ⟨atT,rfl⟩⟩⟩
  · intro a _ x _ y _ ax ay
    rcases ((entry a x).mp ax).2 with ⟨ht,e⟩ | ⟨hn,e⟩ <;> rcases ((entry a y).mp ay).2 with ⟨ht',e'⟩ | ⟨hn',e'⟩
    · exact e.trans e'.symm
    · exact (hn' ht).elim
    · exact (hn ht').elim
    · exact e.trans e'.symm
  · exact ⟨fun h => ((entry a one).mp h).2.elim And.left (fun h => (ne h.2.symm).elim),
      fun h => (entry a one).mpr ⟨ac,.inl ⟨h,rfl⟩⟩⟩

end YesMetaZFC.SetTheory.Internal
