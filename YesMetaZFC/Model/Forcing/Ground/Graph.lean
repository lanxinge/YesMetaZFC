import YesMetaZFC.Model.Forcing.Names.Realization

/-! # 地模型对象的无权小图呈现

直接呈现地模型的成员关系，与名称及滤子无关。外部良基性只在这里消费；
传递包络与小呈现确定节点域，不把整个模型载体提升到小图节点层。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SmallGraph
universe u v
variable (M : SetTheory.Structure.{u})

noncomputable def Ground_rep_d (x : M.Domain) (G : WF_graph.{v}) : Prop :=
  ∃ c : G.Domain → M.Domain, c G.root = x ∧
    (∀ a d, G.mem a d → M.mem (c a) (c d)) ∧
    (∀ d y, M.mem y (c d) → ∃ a, G.mem a d ∧ c a = y)

noncomputable def ground_node_l {I : Type v} (x : M.Domain) (f : I → M.Domain) : Option I → M.Domain
  | none => x
  | some i => f i

noncomputable def ground_graph_l (hM : _root_.WellFounded M.mem) {I : Type v}
    (x : M.Domain) (f : I → M.Domain) : WF_graph.{v} where
  Domain := Option I
  nonempty := ⟨none⟩
  root := none
  mem a d := M.mem (ground_node_l M x f a) (ground_node_l M x f d)
  wf := InvImage.wf (ground_node_l M x f) hM

/-- 一个内部传递包络足以产生该对象的全成员图，无需选择成员的递归呈现。 -/
theorem ground_decode_l (hM : _root_.WellFounded M.mem) (hL : Setlike_d.{u, v} M)
    {x S} (hx : M.mem x S) (hS : M.TransitiveSet S) :
    ∃ G : WF_graph.{v}, Ground_rep_d M x G := by
  obtain_dep ⟨I, f, hf⟩ := hL S
  have hc (a : Option I) : M.mem (ground_node_l M x f a) S := by
    cases a with
    | none => exact hx
    | some i => exact (hf _).mpr ⟨i, rfl⟩
  refine ⟨ground_graph_l M hM x f, ground_node_l M x f, rfl, fun _ _ h => h, ?_⟩
  intro d y hy
  obtain ⟨i, rfl⟩ := (hf y).mp (hS _ (hc d) _ hy)
  exact ⟨some i, hy, rfl⟩

/-- 任意两幅忠实呈现同一地模型对象的小图，都给出同一个商集合。 -/
theorem ground_rep_eq_l {x} {G H : WF_graph.{v}}
    (h : Ground_rep_d M x G) (k : Ground_rep_d M x H) : SG_set.mk G = SG_set.mk H := by
  obtain_dep ⟨c, hc, hf, hb⟩ := h
  obtain_dep ⟨d, hd, kf, kb⟩ := k
  apply SG_set.mk_eq.mpr
  refine ⟨fun a b => c a = d b, ?_, hc.trans hd.symm⟩
  intro a b hab
  constructor
  · intro a' ha
    obtain_dep ⟨b', hb', he⟩ := kb b (c a') (hab ▸ hf a' a ha)
    exact ⟨b', hb', he.symm⟩
  · intro b' hb'
    obtain_dep ⟨a', ha, he⟩ := hb a (d b') (hab.symm ▸ kf b' b hb')
    exact ⟨a', ha, he⟩

noncomputable def Ground_d (x : M.Domain) (y : SG_set.{v}) : Prop :=
  ∃ G : WF_graph.{v}, Ground_rep_d M x G ∧ SG_set.mk G = y

/-- 在同一节点 universe 中直接使用原载体呈现地模型成员关系。 -/
noncomputable def ground_map_l (wf : _root_.WellFounded M.mem) (x : M.Domain) : SG_set.{u} :=
  SG_set.mk (ground_graph_l M wf x id)

theorem ground_setlike_l : Setlike_d.{u,u} M := fun a =>
  ⟨{x // M.mem x a},Subtype.val,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ z.property⟩⟩

private theorem ground_map_at_l (wf : _root_.WellFounded M.mem) (x : M.Domain) (a : Option M.Domain) :
    Ground_rep_d M (ground_node_l M x id a) ((ground_graph_l M wf x id).at_node a) :=
  ⟨ground_node_l M x id,rfl,fun _ _ h => h,fun _ y h => ⟨some y,h,rfl⟩⟩

theorem ground_map_rep_l (wf : _root_.WellFounded M.mem) (x : M.Domain) : Ground_d M x (ground_map_l M wf x) :=
  ⟨ground_graph_l M wf x id,⟨ground_node_l M x id,rfl,fun _ _ h => h,fun _ y h => ⟨some y,h,rfl⟩⟩,rfl⟩

theorem ground_map_full_l (wf : _root_.WellFounded M.mem) (x : M.Domain) (y : SG_set.{u}) :
    y ∈ ground_map_l M wf x ↔ ∃ a, M.mem a x ∧ ground_map_l M wf a = y := by
  let G := ground_graph_l M wf x id
  have same a : SG_set.mk (G.at_node a) = ground_map_l M wf (ground_node_l M x id a) := by
    obtain_dep ⟨H,hH,e⟩ := ground_map_rep_l M wf (ground_node_l M x id a)
    exact (ground_rep_eq_l M (ground_map_at_l M wf x a) hH).trans e
  refine (SG_set.mem_mk G y).trans ⟨?_,?_⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨ground_node_l M x id a,ha,(same a).symm.trans e.symm⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨some a,ha,e.symm.trans (same (some a)).symm⟩

theorem ground_map_injective_l (wf : _root_.WellFounded M.mem) (ext : Extensional M) :
    Function.Injective (ground_map_l M wf) := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y e
    apply ext.eq_of_same_members
    intro a
    constructor
    · intro ha
      have h := (ground_map_full_l M wf x _).mpr ⟨a,ha,rfl⟩
      obtain_dep ⟨b,hb,ab⟩ := (ground_map_full_l M wf y _).mp (e ▸ h)
      exact (ih a ha ab.symm).symm ▸ hb
    · intro ha
      have h := (ground_map_full_l M wf y _).mpr ⟨a,ha,rfl⟩
      obtain_dep ⟨b,hb,ba⟩ := (ground_map_full_l M wf x _).mp (e.symm ▸ h)
      exact ih b hb ba ▸ hb

end YesMetaZFC.Model.Forcing.Internal
