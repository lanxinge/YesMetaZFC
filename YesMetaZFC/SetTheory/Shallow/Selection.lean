import YesMetaZFC.SetTheory.Shallow.Witness
import YesMetaZFC.SetTheory.Shallow.Formula
import YesMetaZFC.SetTheory.DependentChoice

/-! # 内部原像、横截集与逆映射

外部见证只用来证明每个纤维的条件。集合、函数图和选择关系都在给定的模型中构造。
-/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

section
variable (I : 𝒞.Interpretation M)

set_predicate InjOn_d / inj_on_m[𝒞] (F U) in M using I :=
  ⟪∀ x ∈ U, ∀ y ∈ U, ∀ z, Formula.satisfies_orderedPairMem_iff(x, z, F) →
    Formula.satisfies_orderedPairMem_iff(y, z, F) → Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

set_predicate Covers_d / covers_m[𝒞] (F S T) in M using I :=
  ⟪∃ U, subset_sat_l(U, S) ∧ image_sat_l(T, F, U)⟫

set_predicate Transversal_d / transversal_m[𝒞] (F S T) in M using I :=
  ⟪∃ U, subset_sat_l(U, S) ∧ image_sat_l(T, F, U) ∧ InjOn_d(F, U)⟫

set_predicate Extending_d / extending_m[𝒞] (F L S T) in M using I :=
  ⟪∃ U, subset_sat_l(L, U) ∧ subset_sat_l(U, S) ∧ image_sat_l(T, F, U) ∧ InjOn_d(F, U)⟫

set_predicate Submap_d / submap_m[𝒞] (F S T) in M using I :=
  ⟪∃ G, Formula.satisfies_isFunctionFromTo_iff(G, S, T) ∧ ∀ x y,
    Formula.satisfies_orderedPairMem_iff(x, y, G) → Formula.satisfies_orderedPairMem_iff(x, y, F)⟫

set_predicate OntoSubmap_d / onto_submap_m[𝒞] (F S T) in M using I :=
  ⟪∃ U, subset_sat_l(T, U) ∧ ∃ G, Formula.satisfies_isFunctionFromTo_iff(G, S, U) ∧
    Formula.satisfies_isSurjectiveOnto_iff(G, S, U) ∧ ∀ x y,
    Formula.satisfies_orderedPairMem_iff(x, y, G) → Formula.satisfies_orderedPairMem_iff(x, y, F)⟫

set_predicate HasLeft_d / has_left_m[𝒞] (F A B) in M using I :=
  ⟪∃ G, Formula.satisfies_isFunctionFromTo_iff(G, B, A) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, F) → Formula.satisfies_orderedPairMem_iff(y, x, G)⟫

set_predicate HasRight_d / has_right_m[𝒞] (F A B) in M using I :=
  ⟪∃ G, Formula.satisfies_isFunctionFromTo_iff(G, B, A) ∧
    ∀ y x, Formula.satisfies_orderedPairMem_iff(y, x, G) → Formula.satisfies_orderedPairMem_iff(x, y, F)⟫

set_predicate HasInverse_d / has_inverse_m[𝒞] (F A B) in M using I :=
  ⟪∃ G, Formula.satisfies_isFunctionFromTo_iff(G, B, A) ∧ reverse_sat_l(G, F)⟫

end

variable (k : M.Models KP) {A B F S T L : M.Domain}

/-- 不要求单射时，取 S 内的完整原像。不需要选择。 -/
theorem covers_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (h : ∀ y, M.mem y T → ∃ x, M.mem x S ∧ M.PairMember (kp_pair_l k) x y F) :
    Covers_d (kp_pair_l k) F S T := by
  obtain ⟨V, hv⟩ := preimage_exists_l k f T
  obtain ⟨U, hu⟩ := inter_exists_l k S V
  refine ⟨U, fun x hx => ((hu x).mp hx).1, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨x,hx,e⟩ := h y hy
    exact ⟨x, (hu x).mpr ⟨hx, (hv x).mpr ⟨y,hy,e⟩⟩, e⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨z,hz,xz⟩ := (hv x).mp ((hu x).mp hx).2
    exact f.1.2 x z y xz e ▸ hz

/-- 原图限制到子类型时，直接从原图作有界分离。 -/
theorem submap_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (s : M.MemberSubset S A)
    (e : ∀ x, M.mem x S → ∀ y, M.PairMember (kp_pair_l k) x y F → M.mem y T) :
    Submap_d (kp_pair_l k) F S T := by
  obtain ⟨G,h⟩ := res0_exists_l k F S B
  have r := res0_restriction_l k (fn0_of_function_l k f) h
  have g x (hx : M.mem x S) : ∃ y, M.mem y T ∧ M.PairMember (kp_pair_l k) x y G := by
    obtain ⟨y,_,xy⟩ := f.2.2 x (s x hx)
    exact ⟨y,e x hx y xy,(r.2 x y).mpr ⟨hx,xy⟩⟩
  have sub x y (h : M.PairMember (kp_pair_l k) x y G) := ((r.2 x y).mp h).2
  refine ⟨G,⟨⟨r.1,fun x y z c d => f.1.2 x y z (sub _ _ c) (sub _ _ d)⟩,
    fun x => ⟨?_,fun ⟨y,xy⟩ => ((r.2 x y).mp xy).1⟩,g⟩,sub⟩
  intro hx
  obtain ⟨y,_,e⟩ := g x hx
  exact ⟨y,e⟩

/-- 对无原像的输入可统一使用同一个默认值。空定义域单独由反向图处理。 -/
theorem left_graph_l (f : M.IsSetFunctionFromTo (kp_pair_l k) F A B)
    (i : M.IsSetInjective (kp_pair_l k) F) (d : Nonempty_d B → Nonempty_d A) :
    HasLeft_d (kp_pair_l k) F A B := by
  by_cases b : Nonempty_d B
  · obtain ⟨a,ha⟩ := d b
    obtain ⟨D,hD⟩ := KP.kprod_exists_l k B A
    obtainₛ G, hG := ⟪p ∈ D | ∃ y ∈ B, ∃ x ∈ A, kpair0_sat_l(p, y, x) ∧
      (rd_entry0_sat_l(x, y, F) ∨ (x = a ∧ ¬ ∃ t ∈ A, rd_entry0_sat_l(t, y, F)))⟫ via₀ k
    have edge y x (hy : M.mem y B) (hx : M.mem x A) :
        M.PairMember (kp_pair_l k) y x G ↔
        M.PairMember (kp_pair_l k) x y F ∨ (x = a ∧ ¬ ∃ t, M.mem t A ∧ M.PairMember (kp_pair_l k) t y F) := by
      constructor
      · rintro ⟨p,hp,h⟩
        obtain ⟨_,_,_,_,_,e,r⟩ := (hG p).mp h
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp e
        exact r
      · intro r
        obtain ⟨p,hp⟩ := (kp_pair_l k).total y x
        exact ⟨p,hp,(hG p).mpr ⟨(hD p).mpr ⟨y,hy,x,hx,hp⟩,y,hy,x,hx,hp,r⟩⟩
    refine ⟨G,fn0_function_l k ⟨fun p hp => (hD p).mp ((hG p).mp hp).1, ?_, ?_⟩, ?_⟩
    · intro y hy
      by_cases e : ∃ x, M.mem x A ∧ M.PairMember (kp_pair_l k) x y F
      · obtain ⟨x,hx,xy⟩ := e
        exact ⟨x,hx,(edge y x hy hx).mpr (.inl xy)⟩
      exact ⟨a,ha,(edge y a hy ha).mpr (.inr ⟨rfl,e⟩)⟩
    · intro y hy x hx z hz yx yz
      rcases (edge y x hy hx).mp yx with e | ⟨rfl,n⟩ <;>
        rcases (edge y z hy hz).mp yz with g | ⟨rfl,m⟩
      · exact i x z y e g
      · exact (m ⟨x,hx,e⟩).elim
      · exact (n ⟨z,hz,g⟩).elim
      · rfl
    · exact fun x y e => (edge y x (f.output_mem_of_pairMember e) (f.input_mem_of_pairMember e)).mpr (.inl e)
  · obtain ⟨G,g,r⟩ := reverse_exists_l k f i (fun y hy => (b ⟨y,hy⟩).elim)
    exact ⟨G,g,fun x y e => (r x y).mpr e⟩

/-- 每一行若有两个不同的容许值，就容许全部值。固定一个默认值即可统一选取。 -/
theorem prefer_l {D : M.Domain}
    (t : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ M.PairMember (kp_pair_l k) x y D)
    (full : ∀ x, M.mem x A → ∀ y, M.mem y B → ∀ z, M.mem z B →
      M.PairMember (kp_pair_l k) x y D → M.PairMember (kp_pair_l k) x z D →
      y = z ∨ ∀ b, M.mem b B → M.PairMember (kp_pair_l k) x b D) :
    ∃ F, M.IsSetFunctionFromTo (kp_pair_l k) F A B ∧
      ∀ x y, M.PairMember (kp_pair_l k) x y F → M.PairMember (kp_pair_l k) x y D := by
  have d : ∃ b, Nonempty_d A → M.mem b B := by
    by_cases h : Nonempty_d A
    · obtain ⟨x,hx⟩ := h
      obtain ⟨b,hb,_⟩ := t x hx
      exact ⟨b,fun _ => hb⟩
    exact ⟨A,fun e => (h e).elim⟩
  obtain ⟨b,hb⟩ := d
  obtainₛ F, h := ⟪p ∈ D | ∃ x ∈ A, ∃ y ∈ B, kpair0_sat_l(p,x,y) ∧
    (y = b ∨ ¬ rd_entry0_sat_l(x,b,D))⟫ via₀ k
  have sub x y (e : M.PairMember (kp_pair_l k) x y F) :
      M.PairMember (kp_pair_l k) x y D ∧ (y = b ∨ ¬ M.PairMember (kp_pair_l k) x b D) := by
    obtain ⟨p,hp,hf⟩ := e
    obtain ⟨pd,_,_,_,_,xy,m⟩ := (h p).mp hf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp xy
    exact ⟨⟨p,hp,pd⟩,m⟩
  refine ⟨F,fn0_function_l k ⟨fun p hp => ?_,?_,?_⟩,fun x y e => (sub x y e).1⟩
  · obtain ⟨_,x,hx,y,hy,xy,_⟩ := (h p).mp hp
    exact ⟨x,hx,y,hy,xy⟩
  · intro x hx
    by_cases e : M.PairMember (kp_pair_l k) x b D
    · obtain ⟨p,hp,pd⟩ := e
      have v := hb ⟨x,hx⟩
      exact ⟨b,v,p,hp,(h p).mpr ⟨pd,x,hx,b,v,hp,.inl rfl⟩⟩
    obtain ⟨y,hy,p,hp,pd⟩ := t x hx
    exact ⟨y,hy,p,hp,(h p).mpr ⟨pd,x,hx,y,hy,hp,.inr e⟩⟩
  · intro x hx y hy z hz xy xz
    obtain ⟨p,a⟩ := sub x y xy
    obtain ⟨q,c⟩ := sub x z xz
    rcases full x hx y hy z hz p q with eq | all
    · exact eq
    have e := all b (hb ⟨x,hx⟩)
    exact (a.resolve_right (not_not_intro e)).trans (c.resolve_right (not_not_intro e)).symm

variable (z : M.Models ZFC)

local notation "K₀" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "J" => kp_pair_l K₀

/-- 在每个纤维中选一个代表。若旧截面已经命中该纤维，则选它原来的代表。 -/
theorem select_graph_l (h : ∀ y, M.mem y T → ∃ x, M.mem x S ∧ M.PairMember J x y F ∧
    ∀ w, M.mem w L → M.PairMember J w y F → w = x) :
    ∃ G, M.IsSetFunctionFromTo J G T S ∧ ∀ y x, M.PairMember J y x G →
      M.PairMember J x y F ∧ ∀ w, M.mem w L → M.PairMember J w y F → w = x := by
  have k := K₀
  obtain ⟨D,hD⟩ := KP.kprod_exists_l k T S
  obtainₛ R, hR := ⟪p ∈ D | ∃ y ∈ T, ∃ x ∈ S, kpair0_sat_l(p, y, x) ∧
    rd_entry0_sat_l(x, y, F) ∧ ∀ w ∈ L, rd_entry0_sat_l(w, y, F) → w = x⟫ via₀ k
  have total y (hy : M.mem y T) : ∃ x, M.mem x S ∧ M.PairMember J y x R := by
    obtain ⟨x,hx,r⟩ := h y hy
    obtain ⟨p,hp⟩ := (J).total y x
    exact ⟨x,hx,p,hp,(hR p).mpr ⟨(hD p).mpr ⟨y,hy,x,hx,hp⟩,y,hy,x,hx,hp,r⟩⟩
  obtain ⟨G,g,r⟩ := ZFC.uniformize_l J z total
  refine ⟨G,g,fun y x e => ?_⟩
  obtain ⟨p,hp,pr⟩ := r y x e
  obtain ⟨_,_,_,_,_,e',v⟩ := (hR p).mp pr
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp e'
  exact v

theorem right_graph_l (h : M.IsSetSurjectiveOnto J F A B) : HasRight_d J F A B := by
  obtain ⟨L,l⟩ := empty_exists_l K₀
  obtain ⟨G,g,r⟩ := select_graph_l z (S := A) (T := B) (L := L) (F := F) fun y hy => by
    obtain ⟨x,hx,e⟩ := h y hy
    exact ⟨x,hx,e,fun w hw => (l w hw).elim⟩
  exact ⟨G,g,fun y x e => (r y x e).1⟩

theorem extending_l (f : M.IsSetFunctionFromTo J F A B)
    (old : ∀ x, M.mem x L → ∃ y, M.mem y T ∧ M.PairMember J x y F)
    (h : ∀ y, M.mem y T → ∃ x, M.mem x S ∧ M.PairMember J x y F ∧
      ∀ w, M.mem w L → M.PairMember J w y F → w = x) : Extending_d J F L S T := by
  obtain ⟨G,g,r⟩ := select_graph_l z h
  obtain ⟨U,u⟩ := image_exists_l K₀ g T
  refine ⟨U,?_,?_,fun y => ⟨?_,?_⟩,?_⟩
  · intro w hw
    obtain ⟨y,hy,wy⟩ := old w hw
    obtain ⟨x,_,yx⟩ := g.2.2 y hy
    exact (u w).mpr ⟨y,hy,(r y x yx).2 w hw wy |>.symm ▸ yx⟩
  · intro x hx
    obtain ⟨_,_,e⟩ := (u x).mp hx
    exact g.output_mem_of_pairMember e
  · intro hy
    obtain ⟨x,_,yx⟩ := g.2.2 y hy
    exact ⟨x,(u x).mpr ⟨y,hy,yx⟩,(r y x yx).1⟩
  · rintro ⟨x,hx,xy⟩
    obtain ⟨t,ht,tx⟩ := (u x).mp hx
    exact f.1.2 x t y (r t x tx).1 xy ▸ ht
  · intro x hx w hw y xy wy
    obtain ⟨t,_,tx⟩ := (u x).mp hx
    obtain ⟨s,_,sw⟩ := (u w).mp hw
    exact g.1.2 y x w (f.1.2 x t y (r t x tx).1 xy ▸ tx) (f.1.2 w s y (r s w sw).1 wy ▸ sw)

end YesMetaZFC.SetTheory.Shallow
