import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Branch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.MapBounded
import YesMetaZFC.SetTheory.KP.Sigma1Graph

/-! # 在极限长度上沿共尾树枝添入新顶点 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hKP : M.Models KP)
local_alias "I" => kp_pair_l hKP
include hKP

theorem it_limit_order_l {α T B : M.Domain} (h : It_order_d α T)
    (hl : M.IsLimitOrdinal α) (b : It_branch_d α T B) : ∃ β U, M.SuccessorOf β α ∧ It_order_d β U ∧
      ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B) := by
  obtain ⟨β, hβ⟩ := KP.exists_successor hKP α
  have no : ¬ M.mem α α := fun ha => h.ordinal.wellOrder.linear.irrefl α ha ha
  have sc i : M.mem i β ↔ M.mem i α ∨ i = α := (hβ i).trans
    (or_congr Iff.rfl ⟨hKP.1.eq_of_same_members i α, fun e => e ▸ fun _ => Iff.rfl⟩)
  let ρ : Env M 3 := ⟨Fin.cases α (Fin.cases B (fun _ => T)), fun _ => α⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (.conj (Formula.extensionalEq .newest (.bound 2))
        (.disj (Formula.extensionalEq (.bound 1) (.bound 2)) (.mem (.bound 1) (.bound 3))))
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..) (.conj (.atom _ _ _) (.disj (.atom _ _ _) (.mem _ _))) }
  have sat i j : φ.toBinarySchema.denote ρ i j ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l hKP.1, Formula.satisfies_extensionalEq_iff_eq hKP.1, Formula.satisfies_mem_iff]; rfl
  obtain_dep ⟨U, ur⟩ := rw_rel_exists_l hKP φ ρ β
  have us i j := ur.entry_l hKP (x := i) (y := j)
  have bound i j (hr : Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B)) : M.mem i β ∧ M.mem j β := by
    rcases hr with hr | ⟨rfl, rfl | hi⟩
    · exact ⟨(sc i).mpr (Or.inl (h.bound i j hr).1), (sc j).mpr (Or.inl (h.bound i j hr).2)⟩
    · exact ⟨hβ.predecessor_mem, hβ.predecessor_mem⟩
    · exact ⟨(sc i).mpr (Or.inl (b.subset i hi)), hβ.predecessor_mem⟩
  have read i j : Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B) :=
    (us i j).trans ⟨fun hh => (sat i j).mp hh.2.2,
      fun hh => ⟨(bound i j hh).1, (bound i j hh).2, (sat i j).mpr hh⟩⟩
  have old i j (hj : M.mem j α) : Rd_entry_d i j U ↔ Rd_entry_d i j T := (read i j).trans
    ⟨fun hh => hh.elim id (fun hh => (no (hh.1 ▸ hj)).elim), Or.inl⟩
  have tip i : Rd_entry_d i α U ↔ i = α ∨ M.mem i B := (read i α).trans
    ⟨fun hh => hh.elim (fun hh => (no (h.bound i α hh).2).elim) And.right, fun hh => Or.inr ⟨rfl, hh⟩⟩
  have bounds i j (hij : Rd_entry_d i j U) := bound i j ((read i j).mp hij)
  refine ⟨β, U, hβ, ⟨KP.successor_isOrdinal hKP h.ordinal hβ, fun p hp => ?_, bounds,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, read⟩
  · obtain_dep ⟨i, _, j, _, hp, _⟩ := (ur p).mp hp
    exact ⟨i, j, hp⟩
  · intro i hi
    rcases (sc i).mp hi with hi | rfl
    · exact (read i i).mpr (Or.inl (h.refl i hi))
    · exact (tip _).mpr (Or.inl rfl)
  · intro i j k hij hjk
    rcases (sc k).mp (bounds j k hjk).2 with hk | rfl
    · have hjk := (old j k hk).mp hjk
      exact (old i k hk).mpr (h.trans i j k ((old i j (h.bound j k hjk).1).mp hij) hjk)
    · rcases (tip j).mp hjk with rfl | hj
      · exact hij
      · exact (tip i).mpr (Or.inr (b.down i j ((old i j (b.subset j hj)).mp hij) hj))
  · intro i j hij
    rcases (read i j).mp hij with hij | ⟨rfl, rfl | hi⟩
    · exact h.forward i j hij
    · exact Or.inl rfl
    · exact Or.inr (b.subset i hi)
  · intro i j k hik hjk
    rcases (sc k).mp (bounds i k hik).2 with hk | rfl
    · exact (h.chain i j k ((old i k hk).mp hik) ((old j k hk).mp hjk)).imp
        (fun hh => (read i j).mpr (Or.inl hh)) (fun hh => (read j i).mpr (Or.inl hh))
    · rcases (tip i).mp hik with rfl | hi
      · exact Or.inr hjk
      · rcases (tip j).mp hjk with rfl | hj
        · exact Or.inl hik
        · exact (b.chain i j hi hj).imp (fun hh => (read i j).mpr (Or.inl hh)) (fun hh => (read j i).mpr (Or.inl hh))
  · intro i j hj hs
    rcases (sc j).mp hj with hj | rfl
    · obtain_dep ⟨k, hk, pred⟩ := h.predecessor i j hj hs
      exact ⟨k, hk, fun l => (old l j hj).trans ((pred l).trans
        (or_congr Iff.rfl (old l k (h.ordinal.transitive j hj k hk)).symm))⟩
    · exact (it_successor_not_limit_l hKP.1 (h.ordinal.mem hs.predecessor_mem) hs hl).elim
  · intro δ hδ limit i hi
    rcases (sc δ).mp hδ with hδ | rfl
    · obtain_dep ⟨j, hj, hjδ, above⟩ := h.cofinal δ hδ limit i hi
      exact ⟨j, hj, (old j δ hδ).mpr hjδ, above⟩
    · obtain_dep ⟨j, hj, above⟩ := b.cofinal i hi
      exact ⟨j, b.subset j hj, (tip j).mpr (Or.inr hj), above⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 极限处新增的整列嵌入图

旧箭头保持原值，枝上的新箭头读取已构造的极限投影列，新对角线取恒等。
三种定义域互斥，故替代给出真实函数图及精确的双向读取式。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_finish_d / it_finish_m (α G P e i j f) in M :=
  ⟪It_map_d(G, i, j, f) ∨ esp_eq(j, α) ∧ (esp_eq(i, α) ∧ esp_eq(f, e) ∨ jf_entry(i, f, P))⟫

variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

theorem it_finish_unique_kp_l {α T G B P e i j f g : M.Domain}
    (h : It_order_d α T) (gf : M.IsSetFunction I G) (gd : M.IsDomainOf I T G)
    (inside : M.MemberSubset B α) (pf : M.IsSetFunction I P) (pd : M.IsDomainOf I B P)
    (hf : It_finish_d α G P e i j f) (hg : It_finish_d α G P e i j g) : f = g := by
  have no : ¬ M.mem α α := fun ha => h.ordinal.wellOrder.linear.irrefl α ha ha
  have right {k f} (hf : It_map_d G k α f) : False := by
    obtain_dep ⟨r,tag,rf⟩ := hf
    exact no (h.bound k α ⟨r,tag,(gd r).mpr ⟨f,rf⟩⟩).2
  have tip {f} (hf : Rd_entry_d α f P) : False := no (inside α ((pd α).mpr ⟨f, hf⟩))
  rcases hf with hf | ⟨rfl, ⟨rfl, rfl⟩ | hf⟩
  · rcases hg with hg | ⟨rfl, _⟩
    · obtain_dep ⟨r,hr,rf⟩ := hf
      obtain_dep ⟨s,hs,sg⟩ := hg
      exact gf.2 r f g rf (kpair_unique_l M K.1 hs hr ▸ sg)
    · exact (right hf).elim
  · rcases hg with hg | ⟨_, ⟨_, eq⟩ | hg⟩
    · exact (right hg).elim
    · exact eq.symm
    · exact (tip hg).elim
  · rcases hg with hg | ⟨_, ⟨rfl, _⟩ | hg⟩
    · exact (right hg).elim
    · exact (tip hf).elim
    · exact pf.2 i f g hf hg

theorem it_finish_unique_l (Z : M.Models ZF) {α T G B P e i j f g : M.Domain}
    (h : It_order_d α T) (gf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (gd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) T G)
    (inside : M.MemberSubset B α) (pf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
    (pd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P)
    (hf : It_finish_d α G P e i j f) (hg : It_finish_d α G P e i j g) : f = g :=
  it_finish_unique_kp_l (ZF.modelsKP Z) h gf gd inside pf pd hf hg

/-- 追加入腿只需 KP 的有界图收集。两个坐标被新树序的二重并界定。 -/
theorem it_finish_maps_kp_l {α T G B P e U : M.Domain}
    (h : It_order_d α T) (gf : M.IsSetFunction I G) (gd : M.IsDomainOf I T G)
    (inside : M.MemberSubset B α) (pf : M.IsSetFunction I P) (pd : M.IsDomainOf I B P)
    (us : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B))
    (rel : M.IsSetRelation I U) : ∃ H, M.IsSetFunction I H ∧ M.IsDomainOf I U H ∧
      ∀ i j f, It_map_d H i j f ↔ It_finish_d α G P e i j f := by
  obtain ⟨U₁,un₁⟩ := KP.exists_union K U
  obtain ⟨V,un₂⟩ := KP.exists_union K U₁
  have coord {r i j} (hr : M.mem r U) (hp : KPair_d M r i j) (x : M.Domain) (hx : x = i ∨ x = j) : M.mem x V := by
    obtain_dep ⟨p,rp,px⟩ := (kpair_union_l M hp x).mpr hx
    exact (un₂ x).mpr ⟨p,(un₁ p).mpr ⟨r,hr,rp⟩,px⟩
  let ρ : Env M 5 := ⟨fun i => [α,G,P,e,V].get i,fun _ => α⟩
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 6) <| Formula.existsMem (.bound 7) <|
      .conj (kpair0_m (.bound 3) (.bound 1) .newest) <|
        .disj (it_map0_m (.bound 5) (.bound 1) .newest (.bound 2)) <|
          .conj (Formula.extensionalEq .newest (.bound 4)) <|
            .disj (.conj (Formula.extensionalEq (.bound 1) (.bound 4)) (Formula.extensionalEq (.bound 2) (.bound 7)))
              (rd_entry0_m (.bound 1) (.bound 2) (.bound 6))
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
      .disj (it_map0_delta_l ..) <| .conj (.atom ..) <| .disj (.conj (.atom ..) (.atom ..)) (rd_entry0_delta_l ..) }
  let ψ := S1_binary.of_delta0 φ
  have sat r f : ψ.schema.denote ρ r f ↔ ∃ i, M.mem i V ∧ ∃ j, M.mem j V ∧
      KPair_d M r i j ∧ It_finish_d α G P e i j f := by
    rw [S1_binary.of_delta0_sat_l]
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,kpair0_sat_l K.1,Formula.satisfies_extensionalEq_iff_eq K.1,
      it_map0_sat_l K.1,it_map0_iff_l,rd_entry0_sat_l K.1,It_finish_d]
    rfl
  have code {r i j f} (hr : M.mem r U) (hp : KPair_d M r i j) (hf : It_finish_d α G P e i j f) : ψ.schema.denote ρ r f :=
    (sat r f).mpr ⟨i,coord hr hp i (.inl rfl),j,coord hr hp j (.inr rfl),hp,hf⟩
  have total r (hr : M.mem r U) : ∃ f, ψ.schema.denote ρ r f := by
    obtain_dep ⟨i, j, hp⟩ := rel r hr
    rcases (us i j).mp ⟨r, hp, hr⟩ with hij | ⟨rfl, rfl | hi⟩
    · obtain_dep ⟨s,hs,st⟩ := hij
      obtain_dep ⟨f,sf⟩ := (gd s).mp st
      exact ⟨f,code hr hp (.inl ⟨s,hs,sf⟩)⟩
    · exact ⟨e,code hr hp (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)⟩
    · obtain_dep ⟨f, hf⟩ := (pd i).mp hi
      exact ⟨f,code hr hp (.inr ⟨rfl,.inr hf⟩)⟩
  have unique r f g (hf : ψ.schema.denote ρ r f) (hg : ψ.schema.denote ρ r g) : f = g := by
    obtain_dep ⟨i,_,j,_,hp,hf⟩ := (sat r f).mp hf
    obtain_dep ⟨i',_,j',_,hp',hg⟩ := (sat r g).mp hg
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    exact it_finish_unique_kp_l K h gf gd inside pf pd hf hg
  obtain_dep ⟨H,read⟩ := KP.s1_graph_l K ψ ρ U total (fun r _ => unique r)
  have hs r f : Rd_entry_d r f H ↔ M.mem r U ∧ ψ.schema.denote ρ r f := by
    constructor
    · rintro ⟨p,hp,pH⟩
      obtain_dep ⟨s,sU,g,sg,tag⟩ := (read p).mp pH
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp tag
      exact ⟨sU,sg⟩
    · rintro ⟨rU,rf⟩
      obtain_dep ⟨p,hp⟩ := (I).total r f
      exact ⟨p,hp,(read p).mpr ⟨r,rU,f,rf,hp⟩⟩
  have hh : M.IsSetFunction I H := ⟨fun p pH => by
    obtain_dep ⟨r,_,f,_,hp⟩ := (read p).mp pH
    exact ⟨r,f,hp⟩,fun r f g rf rg => unique r f g ((hs r f).mp rf).2 ((hs r g).mp rg).2⟩
  refine ⟨H,hh,fun r => ⟨fun rU => (total r rU).imp fun f rf => (hs r f).mpr ⟨rU,rf⟩,
    fun ⟨f,rf⟩ => ((hs r f).mp rf).1⟩,fun i j f => ⟨?_,?_⟩⟩
  · rintro ⟨r, hp, hrf⟩
    obtain_dep ⟨i',_,j',_,hp',hf⟩ := (sat r f).mp ((hs r f).mp hrf).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
    exact hf
  · intro hf
    obtain_dep ⟨r, hp⟩ := (I).total i j
    have hij : Rd_entry_d i j U := by
      apply (us i j).mpr
      rcases hf with hf | ⟨rfl, ⟨rfl, _⟩ | hf⟩
      · obtain_dep ⟨s,hs,sf⟩ := hf
        exact Or.inl ⟨s,hs,(gd s).mpr ⟨f,sf⟩⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr ((pd i).mpr ⟨f, hf⟩)⟩
    obtain_dep ⟨t, ht, htU⟩ := hij
    have hr := kpair_unique_l M K.1 ht hp ▸ htU
    exact ⟨r,hp,(hs r f).mpr ⟨hr,code hr hp hf⟩⟩

omit K in
theorem it_finish_maps_l (Z : M.Models ZF) {α T G B P e U : M.Domain}
    (h : It_order_d α T) (gf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (gd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) T G)
    (inside : M.MemberSubset B α) (pf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P)
    (pd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P)
    (us : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B))
    (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) U) :
    ∃ H, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) U H ∧
      ∀ i j f, It_map_d H i j f ↔ It_finish_d α G P e i j f :=
  it_finish_maps_kp_l (ZF.modelsKP Z) h gf gd inside pf pd us rel

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 添入目标后的完整初等图与交换律 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 给定完整公式码和一组实际初等入腿，KP 即可延长原图。 -/
theorem it_finish_diagram_kp_l {ω α T Q G B d N W P β U C : M.Domain}
    (codes : Scode_d I ω C) (h : It_diagram_d I ω α T Q G)
    (inside : M.MemberSubset B α) (cone : It_embedding_d I ω B Q G d N W P)
    (hβ : M.SuccessorOf β α) (order : It_order_d β U)
    (us : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B)) :
    ∃ Q' G' e, It_diagram_d I ω β U Q' G' ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x N ∧ x = y) := by
  have no : ¬ M.mem α α := fun ha => h.order.ordinal.wellOrder.linear.irrefl α ha ha
  obtain_dep ⟨Q', qf, qs⟩ := Structure.IsSequenceOfLength.exists_append (value := d) K I
    ⟨h.order.ordinal, h.model_function, h.model_domain⟩ order.ordinal hβ
  have qold i c (hi : M.mem i α) : Rd_entry_d i c Q' ↔ Rd_entry_d i c Q := (qs i c).trans
    ⟨fun hh => hh.elim id (fun hh => (no (hh.1 ▸ hi)).elim), Or.inl⟩
  have qtip c : Rd_entry_d α c Q' ↔ c = d := (qs α c).trans
    ⟨fun hh => hh.elim (fun hh => (no ((h.model_domain α).mpr ⟨c, hh⟩)).elim) And.right,
      fun hh => Or.inr ⟨rfl, hh⟩⟩
  obtain_dep ⟨e,ef,es⟩ := fn0_identity_l K N
  have he : Smap_d I ω d d N N e := smap_identity_of_graph_l I K.1 codes (fn0_function_l K ef) es
  obtain_dep ⟨G', gf, gd, gs⟩ := it_finish_maps_kp_l K h.order h.map_function h.map_domain inside
    cone.function cone.domain (e := e) us order.relation
  have bound {i j f} (hf : It_map_d G i j f) : Rd_entry_d i j T := by
    obtain_dep ⟨r,tag,rf⟩ := hf
    exact ⟨r,tag,(h.map_domain r).mpr ⟨f,rf⟩⟩
  have gold i j f (hj : M.mem j α) : It_map_d G' i j f ↔ It_map_d G i j f := (gs i j f).trans
    ⟨fun hh => hh.elim id (fun hh => (no (hh.1 ▸ hj)).elim), Or.inl⟩
  have typed i j f c X R c' Y S (hf : It_map_d G' i j f) (hc : Rd_entry_d i c Q') (hc' : Rd_entry_d j c' Q')
      (mx : Smdl_d I c X R) (my : Smdl_d I c' Y S) : Smap_d I ω c c' X Y f := by
    rcases (gs i j f).mp hf with hf | ⟨rfl, ⟨rfl, rfl⟩ | hf⟩
    · have hij := h.order.bound i j (bound hf)
      exact h.elementary i j f c X R c' Y S hf ((qold i c hij.1).mp hc) ((qold j c' hij.2).mp hc') mx my
    · have eq := (qtip c).mp hc
      have eq' := (qtip c').mp hc'
      subst c c'
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I mx cone.model
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I my cone.model
      exact he
    · have eq := (qtip c').mp hc'
      subst c'
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I my cone.model
      exact cone.elementary i f c X R hf ((qold i c (inside i ((cone.domain i).mpr ⟨f, hf⟩))).mp hc) mx
  have ident i f (hf : It_map_d G' i i f) x y (hxy : Rd_entry_d x y f) : x = y := by
    rcases (gs i i f).mp hf with hf | ⟨rfl, ⟨_, rfl⟩ | hf⟩
    · exact h.identity i f hf x y hxy
    · exact ((es x y).mp hxy).2
    · exact (no (inside _ ((cone.domain _).mpr ⟨f, hf⟩))).elim
  have commute i j k f g v (hf : It_map_d G' i j f) (hg : It_map_d G' j k g) (hv : It_map_d G' i k v)
      x y z (hxy : Rd_entry_d x y f) (hyz : Rd_entry_d y z g) : Rd_entry_d x z v := by
    rcases (gs j k g).mp hg with hg | ⟨rfl, ⟨rfl, rfl⟩ | hg⟩
    · obtain_dep ⟨hj, hk⟩ := h.order.bound j k (bound hg)
      exact h.comp i j k f g v ((gold i j f hj).mp hf) hg ((gold i k v hk).mp hv) x y z hxy hyz
    · have eq := it_finish_unique_kp_l K h.order h.map_function h.map_domain inside cone.function cone.domain
        ((gs i _ f).mp hf) ((gs i _ v).mp hv)
      exact eq ▸ ((es y z).mp hyz).2 ▸ hxy
    · have hf₀ := (gold i j f (inside j ((cone.domain j).mpr ⟨g, hg⟩))).mp hf
      rcases (gs i _ v).mp hv with hv | ⟨_, ⟨rfl, _⟩ | hv⟩
      · exact (no (h.order.bound i _ (bound hv)).2).elim
      · exact (no (h.order.bound _ j (bound hf₀)).1).elim
      · exact cone.commute i j f v g hf₀ hv hg x y z hxy hyz
  exact_pack ⟨Q', G', e, ⟨order, qf.2.1, qf.2.2, fun i c hc => by
      rcases (qs i c).mp hc with hc | ⟨_, rfl⟩
      · exact h.models i c hc
      · exact ⟨N, W, cone.model⟩,
    gf, gd, typed, ident, commute⟩, qs, gs, es⟩

variable (hZF : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP hZF)

theorem it_finish_diagram_l {ω α T Q G B d N W P β U : M.Domain}
    (hω : M.IsOmega ω) (h : It_diagram_d J ω α T Q G)
    (inside : M.MemberSubset B α) (cone : It_embedding_d J ω B Q G d N W P)
    (hβ : M.SuccessorOf β α) (order : It_order_d β U)
    (us : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B)) :
    ∃ Q' G' e, It_diagram_d J ω β U Q' G' ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x N ∧ x = y) := by
  obtain_dep ⟨_,codes⟩ := scode_exists_l J hZF hω
  exact it_finish_diagram_kp_l (ZF.modelsKP hZF) codes h inside cone hβ order us

theorem it_limit_diagram_l {ω α T Q G B d N W P : M.Domain}
    (hω : M.IsOmega ω) (h : It_diagram_d J ω α T Q G) (hl : M.IsLimitOrdinal α)
    (b : It_branch_d α T B) (cone : It_cone_d J ω B Q G d N W P) :
    ∃ β U Q' G' e, M.SuccessorOf β α ∧ It_diagram_d J ω β U Q' G' ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i B)) ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d) ∧
      ∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f := by
  obtain_dep ⟨β,U,hβ,order,read⟩ := it_limit_order_l (ZF.modelsKP hZF) h.order hl b
  obtain_dep ⟨Q',G',e,next,qs,gs,_⟩ := it_finish_diagram_l hZF hω h b.subset cone.toIt_embedding_d hβ order read
  exact_pack ⟨β,U,Q',G',e,hβ,next,read,qs,gs⟩

end YesMetaZFC.SetTheory.LargeCardinal
