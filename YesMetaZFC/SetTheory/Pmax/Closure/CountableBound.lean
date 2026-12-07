import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.SetTheory.Pmax.Condition.AlmostDisjointTaskIndex

/-! # 弱工作模型内 ω₁ 的可数序数有界性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Cl_countable_eval_d / cl_countable_eval_m (X e f ω n y) in M using (Extensional M) :=
  ⟪(∃ x ∈ X, rd_entry0_sat_l(x,n,e) ∧ rd_entry0_sat_l(x,y,f)) ∨
    ((∀ x ∈ X, ¬ rd_entry0_sat_l(x,n,e)) ∧ Formula.satisfies_extensionalEq_iff_eq(y,ω))⟫

private theorem cl_countable_eval_delta_l {d} (X e f ω n y : Term d) :
    (cl_countable_eval_m X e f ω n y).IsDelta0 :=
  .disj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (.neg (rd_entry0_delta_l ..))) (.atom ..))

/-- 把定义域的实际可数注入反解成自然数下标，空纤维用固定值填补。 -/
theorem cl_countable_domain_bound_l (K : M.Models KP) {ω κ X f : M.Domain} (wκ : M.mem ω κ)
    (bound : ∀ {g}, Fn0_d ω κ g → ∃ b, M.mem b κ ∧ ∀ n y, Rd_entry_d n y g → M.mem y b)
    (count : M.CardinalLessOrEqual (kp_pair_l K) X ω) (fn : Fn0_d X κ f) :
    ∃ b, M.mem b κ ∧ ∀ x y, Rd_entry_d x y f → M.mem y b := by
  classical
  obtain_dep ⟨e,inj⟩ := count
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ cl_countable_eval_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ cl_countable_eval_delta_l .. }
  let ρ : Env M 4 := ⟨fun i => [X,e,f,ω].get i,fun _ => ω⟩
  have sat n y : φ.toBinarySchema.denote ρ n y ↔
      (∃ x, M.mem x X ∧ Rd_entry_d x n e ∧ Rd_entry_d x y f) ∨
        (∀ x, M.mem x X → ¬ Rd_entry_d x n e) ∧ y = ω := readₛ cl_countable_eval_sat_l K.1 ..
  obtain_dep ⟨g,gg,read⟩ := co_bounded_graph_l K φ ρ (A := ω) (B := κ) (fun n _ => by
    by_cases h : ∃ x, M.mem x X ∧ Rd_entry_d x n e
    · obtain_dep ⟨x,xX,xn⟩ := h
      obtain_dep ⟨y,yκ,xy⟩ := fn.2.1 x xX
      exact ⟨y,yκ,(sat n y).mpr (.inl ⟨x,xX,xn,xy⟩)⟩
    · exact ⟨ω,wκ,(sat n ω).mpr (.inr ⟨fun x xX xn => h ⟨x,xX,xn⟩,rfl⟩)⟩)
    (fun n _ y z hy hz => by
      rcases (sat n y).mp hy with ⟨x,xX,xn,xy⟩ | ⟨hy,eqy⟩ <;>
        rcases (sat n z).mp hz with ⟨v,vX,vn,vz⟩ | ⟨hz,eqz⟩
      · exact (fn0_function_l K fn).1.2 x y z xy (inj.2 x v n xn vn ▸ vz)
      · exact (hz x xX xn).elim
      · exact (hy v vX vn).elim
      · exact eqy.trans eqz.symm)
  obtain_dep ⟨b,bκ,cap⟩ := bound gg
  refine ⟨b,bκ,fun x y xy => ?_⟩
  have xX := (fn.bound_l xy).1
  obtain_dep ⟨n,nw,xn⟩ := inj.1.2.2 x xX
  exact cap n y ((read n y).mpr ⟨nw,(sat n y).mpr (.inl ⟨x,xX,xn,xy⟩)⟩)

private set_predicate Cl_count_inj_d / cl_count_inj_m (κ ω F i f) in M using (Extensional M) :=
  ⟪∃ a ∈ κ, rd_entry0_sat_l(i,a,F) ∧ Co_inj0_d(a,ω,f)⟫

private theorem cl_count_inj_delta_l {n} (κ ω F i f : Term n) : (cl_count_inj_m κ ω F i f).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (co_inj0_delta_l ..))

/- 索引池与自然数乘积是不同集合，分别约束所选注入与配对码。 -/
private set_predicate Cl_count_row_d / cl_count_row_m (α ω P κ f J G B q) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, ∃ x ∈ α, ∃ a ∈ ω, ∃ b ∈ ω, ∃ t ∈ P, ∃ g ∈ B, ∃ y ∈ κ,
    kpair0_sat_l(q,n,y) ∧ kpair0_sat_l(t,a,b) ∧ rd_entry0_sat_l(t,n,J) ∧
    rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,g,G) ∧ rd_entry0_sat_l(y,b,g)⟫

private theorem cl_count_row_delta_l {n} (α ω P κ f J G B q : Term n) :
    (cl_count_row_m α ω P κ f J G B q).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- 对每个旧计数指标收集一个对应初段的可数注入，再对全部出现的序数取最小自然数原像。
    因而可数列不能在该模型自己的第一不可数序数上共尾。 -/
theorem cl_countable_bound_l (K : M.Models KP)
    (choice : ∀ A, ∃ ν e, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo (kp_pair_l K) e ν A)
    {ω κ P J α F : M.Domain} (oω : M.IsOrdinal ω)
    (olim : M.IsLimitOrdinal κ) (height : M.IsHartogsNumber (kp_pair_l K) κ ω)
    (prod : M.IsCartesianProduct (kp_pair_l K) P ω ω)
    (pair : M.IsSetInjectionFromTo (kp_pair_l K) J P ω)
    (aκ : M.mem α κ) (fn : Fn0_d α κ F) :
    ∃ β, M.mem β κ ∧ ∀ x a, Rd_entry_d x a F → M.mem a β := by
  classical
  obtain_dep ⟨f,fi⟩ := (height.2 α (olim.1.mem aκ)).mp aκ
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ cl_count_inj_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ cl_count_inj_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [κ,ω,F].get i,fun _ => F⟩
  have read x g : ψ.toBinarySchema.denote ρ x g ↔ Cl_count_inj_d κ ω F x g := readₛ cl_count_inj_sat_l K.1 ..
  obtain ⟨B,box⟩ := KP.collection_exists_d K ψ ρ α (by
    intro x xa
    obtain_dep ⟨a,aκ,xa⟩ := fn.2.1 x xa
    obtain_dep ⟨g,inj⟩ := (height.2 a (olim.1.mem aκ)).mp aκ
    exact ⟨g,(read x g).mpr ⟨a,aκ,xa,(co_inj0_iff_l K).mpr inj⟩⟩)
  obtain_dep ⟨W,ww⟩ := KP.kprod_exists_l K α B
  let χ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (cl_count_inj_m (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (cl_count_inj_delta_l ..))) }
  let η : Env M 5 := ⟨fun i => [α,B,κ,ω,F].get i,fun _ => F⟩
  obtain_dep ⟨R,cut⟩ := KP.separation_exists_d K χ η W
  have sat q : χ.toUnarySchema.denote η q ↔
      ∃ x, M.mem x α ∧ ∃ g, M.mem g B ∧ KPair_d M q x g ∧ Cl_count_inj_d κ ω F x g := by
    simp only [χ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l K.1,cl_count_inj_sat_l K.1]
    rfl
  have good x g : Rd_entry_d x g R ↔ M.mem x α ∧ M.mem g B ∧ Cl_count_inj_d κ ω F x g := by
    constructor
    · rintro ⟨q,tag,hq⟩
      obtain_dep ⟨a,ha,b,hb,c,h⟩ := (sat q).mp ((cut q).mp hq).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag c
      exact ⟨ha,hb,h⟩
    · rintro ⟨ha,hb,h⟩
      obtain_dep ⟨q,tag⟩ := (kp_pair_l K).total x g
      exact ⟨q,tag,(cut q).mpr ⟨(ww q).mpr ⟨x,ha,g,hb,tag⟩,(sat q).mpr ⟨x,ha,g,hb,tag,h⟩⟩⟩
  obtain_dep ⟨ν,e,ord,bj⟩ := choice B
  obtain_dep ⟨G,gf,sub⟩ := co_ordinal_bounded_choice_l K ord bj (R := R) (A := α) (fun x hx => by
    obtain_dep ⟨g,hg,h⟩ := box x hx
    exact ⟨g,hg,(good x g).mpr ⟨hx,hg,(read x g).mp h⟩⟩)
  have inj {x a g} (xa : Rd_entry_d x a F) (xg : Rd_entry_d x g G) :
      M.IsSetInjectionFromTo (kp_pair_l K) g a ω := by
    obtain_dep ⟨a',_,xa',h⟩ := ((good x g).mp (by
      obtain_dep ⟨r,tag,hr⟩ := xg
      exact ⟨r,tag,sub r hr⟩)).2.2
    exact (fn0_function_l K fn).1.2 x a' a xa' xa ▸ (co_inj0_iff_l K).mp h
  apply Classical.byContradiction
  intro no
  have cover y (yκ : M.mem y κ) : ∃ x a, M.mem x α ∧ Rd_entry_d x a F ∧ M.mem y a := by
    obtain_dep ⟨b,bκ,yb⟩ := olim.2.2 y yκ
    have h : ∃ x a, Rd_entry_d x a F ∧ ¬ M.mem a b := Classical.byContradiction fun h =>
      no ⟨b,bκ,fun x a xa => Classical.byContradiction fun na => h ⟨x,a,xa,na⟩⟩
    obtain_dep ⟨x,a,xa,na⟩ := h
    have ha := (fn.bound_l xa).2
    refine ⟨x,a,(fn.bound_l xa).1,xa,?_⟩
    rcases olim.1.wellOrder.linear.compare a ha b bκ with ab | ab | ba
    · exact (K.1.eq_of_same_members a b ab).symm ▸ yb
    · exact (na ab).elim
    · exact (olim.1.mem ha).transitive b ba y yb
  obtain_dep ⟨D,dd⟩ := KP.kprod_exists_l K ω κ
  let ξ : Env M 8 := ⟨fun i => [α,ω,P,κ,f,J,G,B].get i,fun _ => κ⟩
  let δ : Delta0UnarySchema 8 := {
    code := closedₛ cl_count_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ cl_count_row_delta_l .. }
  obtain_dep ⟨L,cutL⟩ := KP.separation_exists_d K δ ξ D
  have rr n y : Rd_entry_d n y L ↔ M.mem n ω ∧ M.mem y κ ∧
      ∃ x, M.mem x α ∧ ∃ a, M.mem a ω ∧ ∃ b, M.mem b ω ∧ ∃ t, M.mem t P ∧
        ∃ g, M.mem g B ∧ KPair_d M t a b ∧ Rd_entry_d t n J ∧ Rd_entry_d x a f ∧
        Rd_entry_d x g G ∧ Rd_entry_d y b g := by
    have sat q : δ.toUnarySchema.denote ξ q ↔ Cl_count_row_d α ω P κ f J G B q := readₛ cl_count_row_sat_l K.1 ..
    constructor
    · rintro ⟨q,tag,hq⟩
      obtain_dep ⟨n',nw,x,xa,a,aw,b,bw,t,tP,g,gB,y',yκ,c,tg,tn,xf,xg,yg⟩ := (sat q).mp ((cutL q).mp hq).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag c
      exact_pack ⟨nw,yκ,x,xa,a,aw,b,bw,t,tP,g,gB,tg,tn,xf,xg,yg⟩
    · rintro ⟨nw,yκ,x,xa,a,aw,b,bw,t,tP,g,gB,tg,tn,xf,xg,yg⟩
      obtain_dep ⟨q,tag⟩ := (kp_pair_l K).total n y
      exact ⟨q,tag,(cutL q).mpr ⟨(dd q).mpr ⟨n,nw,y,yκ,tag⟩,(sat q).mpr
        ⟨n,nw,x,xa,a,aw,b,bw,t,tP,g,gB,y,yκ,tag,tg,tn,xf,xg,yg⟩⟩⟩
  let id : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let ε : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have idread x y : id.toBinarySchema.denote ε x y ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain_dep ⟨I,idfn,idtab⟩ := co_bounded_graph_l K id ε (A := ω) (B := ω)
    (fun x hx => ⟨x,hx,(idread x x).mpr rfl⟩) (fun x _ y z xy xz =>
      ((idread x y).mp xy).symm.trans ((idread x z).mp xz))
  have ωω : M.CardinalLessOrEqual (kp_pair_l K) ω ω := ⟨I,fn0_function_l K idfn,fun x y n xn yn =>
    ((idread x n).mp ((idtab x n).mp xn).2).trans ((idread y n).mp ((idtab y n).mp yn).2).symm⟩
  apply KP.mem_irrefl_d K κ ((height.2 κ height.1).mpr (co_relation_image_bound_l K oω ωω (R := L) ?_ ?_))
  · intro y yκ
    obtain_dep ⟨x,a,xa,xf,ya⟩ := cover y yκ
    obtain_dep ⟨g,gB,xg⟩ := gf.2.1 x xa
    obtain_dep ⟨b,bw,yb⟩ := (inj xf xg).1.2.2 y ya
    obtain_dep ⟨d,dw,xd⟩ := fi.1.2.2 x xa
    obtain_dep ⟨t,tag⟩ := (kp_pair_l K).total d b
    have tP := (prod t).mpr ⟨d,dw,b,bw,tag⟩
    obtain_dep ⟨n,nw,tn⟩ := pair.1.2.2 t tP
    exact ⟨n,nw,(rr n y).mpr ⟨nw,yκ,x,xa,d,dw,b,bw,t,tP,g,gB,tag,tn,xd,xg,yb⟩⟩
  · intro n y z _ _ _ ny nz
    obtain_dep ⟨_,_,i,_,a,_,b,_,t,_,g,_,tag,tn,ia,ig,yg⟩ := (rr n y).mp ny
    obtain_dep ⟨_,_,j,_,a',_,b',_,t',_,g',_,tag',tn',ja,jg,zg⟩ := (rr n z).mp nz
    obtain rfl := pair.2 t t' n tn tn'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain rfl := fi.2 i j a ia ja
    obtain rfl := (fn0_function_l K gf).1.2 i g g' ig jg
    obtain_dep ⟨c,_,ic⟩ := fn.2.1 i (fi.1.input_mem_of_pairMember ia)
    exact (inj ic ig).2 y z b yg zg

/-- 传递工作模型自身的自然数配对实现了可数有界性所需的计数图。 -/
theorem cl_countable_bound_inside_l {L : Structure.{u}} (Z : M.Models ZF)
    (K : L.Models KP) (sep : Sep_schema_d L)
    (choice : ∀ A, ∃ ν e, L.IsOrdinal ν ∧ L.IsSetBijectionFromTo (kp_pair_l K) e ν A)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {ω κ α F : L.Domain} (hw : L.IsOmega ω) (mw : M.IsOmega (e ω))
    (height : L.IsHartogsNumber (kp_pair_l K) κ ω)
    (aκ : L.mem α κ) (fn : Fn0_d α κ F) :
    ∃ β, L.mem β κ ∧ ∀ x a, Rd_entry_d x a F → L.mem a β := by
  obtain_dep ⟨P,J,grid,pair⟩ := co_ad_nat_index_l Z K sep e ei full hw mw
  exact cl_countable_bound_l K choice (hw.isOrdinal K) (co_hartogs_omega_limit_l K hw height) height
    ((oc_grid_read_l K.1 (KP.exists_pair K)).mp grid) pair aκ fn

end YesMetaZFC.SetTheory.Pmax
