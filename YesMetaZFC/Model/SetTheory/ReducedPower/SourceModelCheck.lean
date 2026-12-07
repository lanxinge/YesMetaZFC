import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 原约化幂商的有界检验 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Smdl0_d / smdl0_m (c X R) in M using hE :=
  ⟪kpair0_sat_l(c,X,R) ∧ (∃ x ∈ X, ⊤) ∧
    ∀ p ∈ R, ∃ x ∈ X, ∃ y ∈ X, kpair0_sat_l(p,x,y)⟫

theorem smdl0_delta_l {n} (c X R : Term n) : (smdl0_m c X R).IsDelta0 :=
  .conj (kpair0_delta_l ..) (.conj (.existsMem _ .truth)
    (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))

variable (kp : M.Models KP)
local_alias "I" => kp_pair_l kp

theorem smdl0_iff_l {c X R : M.Domain} : Smdl0_d c X R ↔ Smdl_d I c X R := by
  constructor
  · rintro ⟨code,ne,rule⟩
    refine ⟨code,ne.imp (fun _ h => h.1),fun p hp => ?_,?_⟩
    · obtain_dep ⟨x,_,y,_,p₀⟩ := rule p hp
      exact ⟨x,y,p₀⟩
    · rintro x y ⟨p,p₀,hp⟩
      obtain_dep ⟨a,ha,b,hb,p₁⟩ := rule p hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M p₀ p₁
      exact ⟨ha,hb⟩
  · rintro ⟨code,ne,rel,ty⟩
    refine ⟨code,ne.imp (fun _ h => ⟨h,trivial⟩),fun p hp => ?_⟩
    obtain_dep ⟨x,y,p₀⟩ := rel p hp
    have h := ty x y ⟨p,p₀,hp⟩
    exact ⟨x,h.1,y,h.2,p₀⟩

variable (hE : Extensional M) in
set_predicate Rp_rel0_d / rp_rel0_m (Q U R f g) in M using hE :=
  ⟪∃ A ∈ U, ∀ i ∈ A, ∃ x ∈ Q, ∃ y ∈ Q,
    rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ rd_entry0_sat_l(x,y,R)⟫

theorem rp_rel0_delta_l {n} (Q U R f g : Term n) : (rp_rel0_m Q U R f g).IsDelta0 :=
  .existsMem _ (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

variable (hE : Extensional M) in
set_predicate Rp_map0_d / rp_map0_m (D Q U G p C) in M using hE :=
  ⟪(∀ f ∈ G, Fn0_d(D,Q,f)) ∧ Fn0_d(G,C,p) ∧ (∀ B ∈ C, ∃ f ∈ G, rd_entry0_sat_l(f,B,p)) ∧
    ∀ f ∈ G, ∀ B ∈ C, rd_entry0_sat_l(f,B,p) →
    B ⊆ G ∧ ∀ g ∈ G, g ∈ B ↔ Rp_eq_d(Q,U,f,g)⟫

theorem rp_map0_delta_l {n} (D Q U G p C : Term n) : (rp_map0_m D Q U G p C).IsDelta0 := by
  refine .conj (.forallMem _ (fn0_delta_l ..)) (.conj (fn0_delta_l ..) ?_)
  exact .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _) (rp_eq_delta_l ..)))))))

/-- 从同一投影读取完整值域与每个等价类。类的全局等式由子集界恢复。 -/
theorem rp_map0_iff_l {D Q U G p C : M.Domain} : Rp_map0_d D Q U G p C ↔ Rp_map_d I D Q U G p C := by
  constructor
  · rintro ⟨fs,fn,ran,classes⟩
    have cls {f B} (h : Rd_entry_d f B p) : Rp_class_d Q U G f B := by
      obtain_dep ⟨fG,BC⟩ := fn.bound_l h
      obtain_dep ⟨sub,read⟩ := classes f fG B BC h
      exact fun g => ⟨fun hg => ⟨sub g hg,(read g (sub g hg)).mp hg⟩,
        fun ⟨hg,e⟩ => (read g hg).mpr e⟩
    refine ⟨fs,fn0_function_l kp fn,fun B => ⟨fun h => (ran B h).imp fun _ h => h.2,
      fun ⟨_,h⟩ => (fn.bound_l h).2⟩,fun f B => ⟨fun h => ⟨(fn.bound_l h).1,cls h⟩,?_⟩⟩
    rintro ⟨fG,BC⟩
    obtain_dep ⟨E,_,fE⟩ := fn.2.1 f fG
    have e := kp.1.eq_of_same_members B E (fun g => (BC g).trans ((cls fE g).symm))
    exact e.symm ▸ fE
  · intro h
    refine ⟨h.functions,fn0_of_function_l kp h.projection,fun B BC => ?_,fun f _ B _ fB => ?_⟩
    · obtain_dep ⟨f,hf⟩ := (h.range B).mp BC
      exact ⟨f,h.projection.input_mem_of_pairMember hf,hf⟩
    · have read := ((h.classes f B).mp fB).2
      exact ⟨fun g hg => ((read g).mp hg).1,fun g hg => (read g).trans (and_iff_right hg)⟩

variable (hE : Extensional M) in
set_predicate Rp_model0_d / rp_model0_m (D Q U R c G p C T) in M using hE :=
  ⟪Rp_map0_d(D,Q,U,G,p,C) ∧ Smdl0_d(c,C,T) ∧
    ∀ f ∈ G, ∀ g ∈ G, ∀ B ∈ C, ∀ E ∈ C,
      rd_entry0_sat_l(f,B,p) → rd_entry0_sat_l(g,E,p) →
      (rd_entry0_sat_l(B,E,T) ↔ Rp_rel0_d(Q,U,R,f,g))⟫

theorem rp_model0_delta_l {n} (D Q U R c G p C T : Term n) : (rp_model0_m D Q U R c G p C T).IsDelta0 :=
  .conj (rp_map0_delta_l ..) (.conj (smdl0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.iff (rd_entry0_delta_l ..) (rp_rel0_delta_l ..)))))))))

/-- 检验精确恢复实际规范商，包括旧投影的核及原商关系。 -/
theorem rp_model0_iff_l {D Q U R c G p C T : M.Domain} :
    Rp_model0_d D Q U R c G p C T ↔ Rp_model_d I D Q U R c G p C T := by
  constructor
  · rintro ⟨map,code,rel⟩
    refine ⟨(rp_map0_iff_l kp).mp map,(smdl0_iff_l kp).mp code,fun f g B E fB gE => ?_⟩
    have a := map.2.1.bound_l fB
    have b := map.2.1.bound_l gE
    exact rel f a.1 g b.1 B a.2 E b.2 fB gE
  · intro h
    exact ⟨(rp_map0_iff_l kp).mpr h.map,(smdl0_iff_l kp).mpr h.code,fun f _ g _ B _ E _ =>
      h.relation f g B E⟩

end YesMetaZFC.SetTheory.Internal
