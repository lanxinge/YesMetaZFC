import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.KP.Sigma1Graph
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Graph

/-! # 规范函数的实际序型证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Cl_slice0_d / cl_slice0_m (i β p A R θ F) in M using K, K.1 :=
  ⟪A ⊆ β ∧ (∀ a ∈ β, a ∈ A ↔ ∃ j ∈ i, rd_entry0_sat_l(j,a,p)) ∧
    rd_graph_sat_l[.mem] (A,A,A,R) ∧ wc_iso_sat_l(A,R,θ,F)⟫

theorem cl_slice0_delta_l {n} (i β p A R θ F : Term n) : (cl_slice0_m i β p A R θ F).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
    (.conj (rd_graph_delta_l .mem ..) (wc_iso_delta_l ..)))

theorem Cl_slice0_d.carrier_l {i β p A R θ F x : M.Domain} (h : Cl_slice0_d i β p A R θ F) :
    M.mem x A ↔ M.mem x β ∧ ∃ j, M.mem j i ∧ Rd_entry_d j x p :=
  ⟨fun hx => ⟨h.1 x hx,(h.2.1 x (h.1 x hx)).mp hx⟩,fun ⟨xb,hx⟩ => (h.2.1 x xb).mpr hx⟩

theorem cl_mem_graph_l (K : M.Models KP) {A R x y : M.Domain} (h : Rd_fun_d .mem A A A R) :
    Rd_entry_d x y R ↔ M.mem x A ∧ M.mem y A ∧ M.mem x y := by
  constructor
  · rintro ⟨t,tag,ht⟩
    obtain_dep ⟨a,b,ha,hb,ab,code⟩ := (h t).mp ht
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag code
    exact ⟨ha,hb,ab⟩
  · rintro ⟨hx,hy,xy⟩
    obtain_dep ⟨t,tag⟩ := (kp_pair_l K).total x y
    exact ⟨t,tag,(h t).mpr ⟨x,y,hx,hy,xy,tag⟩⟩

/-- 在同一个 KP 加分离模型中对 π``i∩β 取实际传递坍塌。 -/
theorem cl_slice_exists_l (K : M.Models KP) (sep : Sep_schema_d M) {i β p : M.Domain}
    (o : M.IsOrdinal β) : ∃ A R θ F, Cl_slice0_d i β p A R θ F := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => p),fun _ => p⟩
  have read x : φ.toUnarySchema.denote ρ x ↔ ∃ j, M.mem j i ∧ Rd_entry_d j x p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l K.1]
    rfl
  obtain_dep ⟨A,hA⟩ := KP.separation_exists_d K φ ρ β
  have cut x := (hA x).trans (and_congr_right (fun _ => read x))
  have sub : M.MemberSubset A β := fun x hx => ((cut x).mp hx).1
  obtain_dep ⟨R,hR⟩ := rd_fun_exists_l K .mem A A A
  have edge {x y} := cl_mem_graph_l (x := x) (y := y) K hR
  have wf : Wf_rel_d A R := by
    intro B h ne
    obtain_dep ⟨a,ha,min⟩ := KP.mem_minimal_exists_d K ne
    exact ⟨a,ha,fun b hb ba => min b hb ((edge.mp ba).2.2)⟩
  have ext : Wc_ext_d A R := by
    intro x hx y hy same
    rcases o.wellOrder.linear.compare x (sub x hx) y (sub y hy) with eq | xy | yx
    · exact K.1.eq_of_same_members x y eq
    · exact (KP.mem_irrefl_d K x (((edge.mp ((same x hx).mpr (edge.mpr ⟨hx,hy,xy⟩)))).2.2)).elim
    · exact (KP.mem_irrefl_d K y (((edge.mp ((same y hy).mp (edge.mpr ⟨hy,hx,yx⟩)))).2.2)).elim
  obtain_dep ⟨θ,F,iso⟩ := wc_iso_exists_l K sep wf ext
  exact_pack ⟨A,R,θ,F,sub,fun x xb => (cut x).trans (and_iff_right xb),hR,iso⟩

/-- 从原序数的隶属传递性读出坍塌像仍是序数。 -/
theorem cl_slice_ordinal_l (K : M.Models KP) {i β p A R θ F : M.Domain}
    (o : M.IsOrdinal β) (h : Cl_slice0_d i β p A R θ F) : M.IsOrdinal θ := by
  have iso := h.2.2.2
  have move {a b x y} (ax : Rd_entry_d a x F) (by₀ : Rd_entry_d b y F) : M.mem a b ↔ M.mem x y := by
    have p := iso.function.bound_l ax
    have q := iso.function.bound_l by₀
    exact ⟨fun ab => (iso.member a p.1 b q.1 x p.2 y q.2 ax by₀).mp
      ((cl_mem_graph_l K h.2.2.1).mpr ⟨p.1,q.1,ab⟩),fun xy =>
      ((cl_mem_graph_l K h.2.2.1).mp ((iso.member a p.1 b q.1 x p.2 y q.2 ax by₀).mpr xy)).2.2⟩
  have cmp x (hx : M.mem x θ) y (hy : M.mem y θ) : M.SameMembers x y ∨ M.mem x y ∨ M.mem y x := by
    obtain_dep ⟨a,ha,ax⟩ := iso.onto x hx
    obtain_dep ⟨b,hb,by₀⟩ := iso.onto y hy
    rcases o.wellOrder.linear.compare a (h.1 a ha) b (h.1 b hb) with eq | ab | ba
    · exact .inl (by
        have e := K.1.eq_of_same_members a b eq
        have v := (fn0_function_l K iso.function).1.2 a x y ax (e.symm ▸ by₀)
        exact v ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((move ax by₀).mp ab))
    · exact .inr (.inr ((move by₀ ax).mp ba))
  refine ⟨iso.transitive,⟨⟨fun x _ => KP.mem_irrefl_d K x,?_,cmp⟩,?_⟩⟩
  · intro x hx y hy z hz xy yz
    obtain_dep ⟨a,ha,ax⟩ := iso.onto x hx
    obtain_dep ⟨b,hb,by₀⟩ := iso.onto y hy
    obtain_dep ⟨c,hc,cz⟩ := iso.onto z hz
    exact (move ax cz).mp (o.wellOrder.linear.trans a (h.1 a ha) b (h.1 b hb) c (h.1 c hc)
      ((move ax by₀).mpr xy) ((move by₀ cz).mpr yz))
  · intro B sub ne
    obtain_dep ⟨x,hx,min⟩ := KP.mem_minimal_exists_d K ne
    exact ⟨x,hx,fun y hy => (cmp x (sub x hx) y (sub y hy)).elim Or.inl
      (fun h => h.elim Or.inr (fun yx => (min y hy yx).elim))⟩

/-- 同一有界初段的序型唯一。只在实际良基关系上调用坍塌值唯一性。 -/
theorem cl_slice_unique_l (K : M.Models KP) (sep : Sep_schema_d M) {i β p A R θ F A' R' θ' F' : M.Domain}
    (h : Cl_slice0_d i β p A R θ F) (g : Cl_slice0_d i β p A' R' θ' F') : θ = θ' := by
  have eq := K.1.eq_of_same_members A A' fun x => h.carrier_l.trans g.carrier_l.symm
  subst A'
  have er := rd_fun_unique_l K.1 h.2.2.1 g.2.2.1
  subst R'
  have f := h.2.2.2
  have f' := g.2.2.2
  have wf := f.well_founded_l K
  have sub {θ F θ' F'} (u : Wc_iso_d A R θ F) (v : Wc_iso_d A R θ' F') : M.MemberSubset θ θ' := by
    intro x hx
    obtain_dep ⟨a,ha,ax⟩ := u.onto x hx
    obtain_dep ⟨y,hy,ay⟩ := v.function.2.1 a ha
    exact (wc_value_unique_l K.1 sep wf ⟨F,u.graph_l,ax⟩ ⟨F',v.graph_l,ay⟩).symm ▸ hy
  exact K.1.eq_of_same_members θ θ' fun x => ⟨sub f f' x,sub f' f x⟩

/-- 对较大初段的塌缩图作实际限制。旧元素的前驱没有变化，故塌缩值相同。 -/
theorem cl_initial_rank_l (K : M.Models KP) (sep : Sep_schema_d M)
    {A R θ F B S τ G a x y : M.Domain} (nested : M.MemberSubset A B)
    (down : ∀ b, M.mem b A → ∀ c, M.mem c B → Rd_entry_d c b S → M.mem c A)
    (same : ∀ c b, M.mem c A → M.mem b A → (Rd_entry_d c b R ↔ Rd_entry_d c b S))
    (lo : Wc_iso_d A R θ F) (hi : Wc_iso_d B S τ G)
    (ax : Rd_entry_d a x F) (ay : Rd_entry_d a y G) : x = y := by
  obtain_dep ⟨L,cut⟩ := res0_exists_l K G A τ
  have rest := res0_restriction_l K hi.function cut
  have read {b v} := rest.2 b v
  have graph : Wc_graph_d A R L := by
    refine ⟨rest.1,?_⟩
    intro b v bv
    obtain_dep ⟨hb,bv'⟩ := read.mp bv
    refine ⟨hb,fun c hc _ => ?_,fun t => ?_⟩
    · obtain_dep ⟨w,_,cw⟩ := hi.function.2.1 c (nested c hc)
      exact ⟨w,read.mpr ⟨hc,cw⟩⟩
    · refine ((hi.graph_l.2 b v bv').2.2 t).trans ?_
      constructor
      · rintro ⟨c,hc,cb,ct⟩
        have ca := down b hb c hc cb
        exact ⟨c,ca,(same c b ca hb).mpr cb,read.mpr ⟨ca,ct⟩⟩
      · rintro ⟨c,hc,cb,ct⟩
        exact ⟨c,nested c hc,(same c b hc hb).mp cb,(read.mp ct).2⟩
  exact wc_value_unique_l K.1 sep (lo.well_founded_l K) ⟨F,lo.graph_l,ax⟩
    ⟨L,graph,read.mpr ⟨(lo.function.bound_l ax).1,ay⟩⟩

/-- 大截面的塌缩图在小截面上给出原来的序位。 -/
theorem cl_slice_rank_l (K : M.Models KP) (sep : Sep_schema_d M)
    {i β γ p A R θ F B S τ G a x y : M.Domain}
    (o : M.IsOrdinal β) (sub : M.MemberSubset β γ)
    (h : Cl_slice0_d i β p A R θ F) (g : Cl_slice0_d i γ p B S τ G)
    (ax : Rd_entry_d a x F) (ay : Rd_entry_d a y G) : x = y := by
  have nested : M.MemberSubset A B := fun b hb =>
    g.carrier_l.mpr ⟨sub b (h.1 b hb),(h.carrier_l.mp hb).2⟩
  refine cl_initial_rank_l K sep nested (fun b hb c hc cb => ?_)
    (fun c b hc hb => ?_) h.2.2.2 g.2.2.2 ax ay
  · have cb' := ((cl_mem_graph_l K g.2.2.1).mp cb).2.2
    exact h.carrier_l.mpr ⟨o.transitive b (h.1 b hb) c cb',(g.carrier_l.mp hc).2⟩
  · exact ⟨fun e => (cl_mem_graph_l K g.2.2.1).mpr
      ⟨nested c hc,nested b hb,((cl_mem_graph_l K h.2.2.1).mp e).2.2⟩,
      fun e => (cl_mem_graph_l K h.2.2.1).mpr ⟨hc,hb,((cl_mem_graph_l K g.2.2.1).mp e).2.2⟩⟩

/-- 较小截面的序型恰是分界点在大截面中的序位。 -/
theorem cl_slice_point_l (K : M.Models KP) (sep : Sep_schema_d M)
    {i β γ p A R θ F B S τ G y : M.Domain}
    (o : M.IsOrdinal γ) (h : Cl_slice0_d i β p A R θ F) (g : Cl_slice0_d i γ p B S τ G)
    (by₀ : Rd_entry_d β y G) : θ = y := by
  have lo := h.2.2.2
  have hi := g.2.2.2
  have bg := (hi.function.bound_l by₀).1
  have bγ := g.1 β bg
  have sub := o.transitive β bγ
  apply K.1.eq_of_same_members
  intro x
  refine ⟨fun hx => ?_,fun hx => ?_⟩
  · obtain_dep ⟨a,ha,ax⟩ := lo.onto x hx
    have aB := g.carrier_l.mpr ⟨sub a (h.1 a ha),(h.carrier_l.mp ha).2⟩
    obtain_dep ⟨v,_,av⟩ := hi.function.2.1 a aB
    have eq := cl_slice_rank_l K sep (o.mem bγ) sub h g ax av
    exact eq.symm ▸ ((hi.graph_l.2 β y by₀).2.2 v).mpr
      ⟨a,aB,(cl_mem_graph_l K g.2.2.1).mpr ⟨aB,bg,h.1 a ha⟩,av⟩
  · obtain_dep ⟨a,ha,ab,ax⟩ := ((hi.graph_l.2 β y by₀).2.2 x).mp hx
    have aA := h.carrier_l.mpr ⟨((cl_mem_graph_l K g.2.2.1).mp ab).2.2,(g.carrier_l.mp ha).2⟩
    obtain_dep ⟨v,vθ,av⟩ := lo.function.2.1 a aA
    exact cl_slice_rank_l K sep (o.mem bγ) sub h g av ax ▸ vθ

end YesMetaZFC.SetTheory.Pmax
