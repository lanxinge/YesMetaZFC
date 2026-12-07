import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArrows

/-! # 原线性迭代图的完整有界检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_linear0_d / il_linear0_m (α T) in M using hE :=
  ⟪KP.ord0_sat_l(α) ∧ (∀ p ∈ T, ∃ i ∈ α, ∃ j ∈ α, kpair0_sat_l(p,i,j)) ∧
    ∀ i ∈ α, ∀ j ∈ α, rd_entry0_sat_l(i,j,T) ↔ Formula.satisfies_extensionalEq_iff_eq(i,j) ∨ i ∈ j⟫

theorem il_linear0_delta_l {n} (α T : Term n) : (il_linear0_m α T).IsDelta0 :=
  .conj (KP.ord0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.disj (.atom _ _ _) (.mem _ _))))))

theorem il_linear0_iff_l (hE : Extensional M) {α T : M.Domain} : Il_linear0_d α T ↔
    It_order_d α T ∧ (∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) := by
  constructor
  · rintro ⟨ord,pairs,linear⟩
    have bounds i j : Rd_entry_d i j T → M.mem i α ∧ M.mem j α := by
      rintro ⟨p,pair,h⟩
      obtain_dep ⟨i',iα,j',jα,pair'⟩ := pairs p h
      obtain_dep ⟨ei,ej⟩ := kpair_injective_l M pair' pair
      exact ⟨ei ▸ iα,ej ▸ jα⟩
    have forward i j (h : Rd_entry_d i j T) := let b := bounds i j h; (linear i b.1 j b.2).mp h
    have edge {i j : M.Domain} (jα : M.mem j α) (ij : M.mem i j) :=
      (linear i (ord.transitive j jα i ij) j jα).mpr (.inr ij)
    have refl i (iα : M.mem i α) := (linear i iα i iα).mpr (.inl rfl)
    refine ⟨⟨ord,fun p pT => ?_,bounds,refl,?_,forward,?_,?_,?_⟩,fun _ _ => edge⟩
    · obtain_dep ⟨i,_,j,_,h⟩ := pairs p pT
      exact ⟨i,j,h⟩
    · intro i j k ij jk
      rcases forward i j ij with rfl | h
      · exact jk
      rcases forward j k jk with rfl | h'
      · exact ij
      exact edge (bounds j k jk).2 ((ord.mem (bounds j k jk).2).transitive j h' i h)
    · intro i j k ik jk
      have iα := (bounds i k ik).1
      have jα := (bounds j k jk).1
      rcases ord.wellOrder.linear.compare i iα j jα with h | h | h
      · exact .inl ((linear i iα j jα).mpr (.inl (hE.eq_of_same_members i j h)))
      · exact .inl (edge jα h)
      · exact .inr (edge iα h)
    · intro i j jα s
      have ij := s.predecessor_mem
      have iα := ord.transitive j jα i ij
      refine ⟨i,ij,fun x => ⟨?_,?_⟩⟩
      · intro xj
        rcases forward x j xj with eq | h
        · exact .inl eq
        rcases (s x).mp h with xi | eq
        · exact .inr (edge iα xi)
        · exact .inr ((hE.eq_of_same_members x i eq).symm ▸ refl i iα)
      · rintro (eq | xi)
        · exact eq.symm ▸ refl j jα
        apply edge jα
        apply (s x).mpr
        rcases forward x i xi with eq | h
        · exact .inr (fun v => eq ▸ (Iff.rfl : M.mem v x ↔ M.mem v x))
        · exact .inl h
    · exact fun j jα _ i ij => ⟨i,ij,edge jα ij,.inl rfl⟩
  · rintro ⟨order,linear⟩
    refine ⟨order.ordinal,?_,fun i iα j jα => ⟨order.forward i j,?_⟩⟩
    · intro p pT
      obtain_dep ⟨i,j,ij⟩ := order.relation p pT
      have h := order.bound i j ⟨p,ij,pT⟩
      exact ⟨i,h.1,j,h.2,ij⟩
    · rintro (rfl | ij)
      · exact order.refl i iα
      · exact linear i j jα ij

variable (ext : Extensional M) in
set_predicate Il_history_core0_d / il_history_core0_m (S α T Q G) in M using ext :=
  ⟪Il_linear0_d(α,T) ∧ Fn0_d(α,S,Q) ∧ Fn0_d(T,S,G) ∧
    (∀ i ∈ α, ∀ c ∈ S, rd_entry0_sat_l(i,c,Q) → ∃ X ∈ S, ∃ R ∈ S, Smdl0_d(c,X,R)) ∧
    (∀ i ∈ α, ∀ f ∈ S, It_map0_d(G,i,i,f) → ∀ x ∈ S, ∀ y ∈ S, rd_entry0_sat_l(x,y,f) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ i ∈ α, ∀ j ∈ α, ∀ k ∈ α, ∀ f ∈ S, ∀ g ∈ S, ∀ h ∈ S,
      It_map0_d(G,i,j,f) → It_map0_d(G,j,k,g) → It_map0_d(G,i,k,h) →
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(y,z,g) → rd_entry0_sat_l(x,z,h))⟫

theorem il_history_core0_delta_l {n} (S α T Q G : Term n) : (il_history_core0_m S α T Q G).IsDelta0 := by
  refine .conj (il_linear0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) ?_))
  refine .conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (smdl0_delta_l ..)))))) ?_
  refine .conj (.forallMem _ (.forallMem _ (.imp (it_map0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom _ _ _))))))) ?_
  iterate 6 apply Formula.IsDelta0.forallMem
  refine .imp (it_map0_delta_l ..) (.imp (it_map0_delta_l ..) (.imp (it_map0_delta_l ..) ?_))
  iterate 3 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

variable (kp : M.Models KP) in
set_predicate Il_history_diagram0_d / il_history_diagram0_m (S ω L C α T Q G W A) in M using kp, kp.1 :=
  ⟪Il_history_core0_d(S,α,T,Q,G) ∧ Il_history_arrows0_d(S,ω,L,C,α,T,Q,G,W,A)⟫

theorem il_history_diagram0_delta_l {n} (S ω L C α T Q G W A : Term n) :
    (il_history_diagram0_m S ω L C α T Q G W A).IsDelta0 :=
  .conj (il_history_core0_delta_l ..) (il_history_arrows0_delta_l ..)

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原表的有界校验和实际初等图一起读出线性整图。 -/
theorem Il_history_core0_d.read_l {S ω α T Q G : M.Domain}
    (tr : M.TransitiveSet S) (gS : M.mem G S) (core : Il_history_core0_d S α T Q G)
    (arrows : ∀ i j f c X R d Y V, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
      Smdl_d I c X R → Smdl_d I d Y V → Smap_d I ω c d X Y f) :
    It_diagram_d I ω α T Q G ∧ (∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) := by
  have js {i j f : M.Domain} (h : It_map_d G i j f) : M.mem f S := by
    obtain_dep ⟨r,_,rf⟩ := h
    exact (rd_entry_transitive_l tr gS rf).2
  obtain_dep ⟨tree,q,g,models,ids,comp⟩ := core
  obtain_dep ⟨order,lin⟩ := (il_linear0_iff_l Z.1).mp tree
  let qf := fn0_function_l kp q
  let gf := fn0_function_l kp g
  have ht {i j f : M.Domain} (m : It_map_d G i j f) : Rd_entry_d i j T := by
    obtain_dep ⟨r,pair,rf⟩ := m
    exact ⟨r,pair,(gf.2.1 r).mpr ⟨f,rf⟩⟩
  refine ⟨⟨order,qf.1,qf.2.1,?_,gf.1,gf.2.1,arrows,?_,?_⟩,lin⟩
  · intro i c ic
    have h := q.bound_l ic
    obtain_dep ⟨X,_,R,_,m⟩ := models i h.1 c h.2 ic
    exact ⟨X,R,(smdl0_iff_l kp).mp m⟩
  · intro i f m x y xy
    have iα := (order.bound i i (ht m)).1
    have v := rd_entry_transitive_l tr (js m) xy
    exact ids i iα f (js m) (it_map0_iff_l.mpr m) x v.1 y v.2 xy
  · intro i j k f g h ij jk ik x y z xy yz
    have b := order.bound i j (ht ij)
    have xys := rd_entry_transitive_l tr (js ij) xy
    have yzs := rd_entry_transitive_l tr (js jk) yz
    exact comp i b.1 j b.2 k (order.bound j k (ht jk)).2 f (js ij) g (js jk) h (js ik)
      (it_map0_iff_l.mpr ij) (it_map0_iff_l.mpr jk) (it_map0_iff_l.mpr ik) x xys.1 y xys.2 z yzs.2 xy yz

theorem il_history_core0_archive_l {S ω α T Q G : M.Domain}
    (tr : M.TransitiveSet S) (qS : M.mem Q S) (gS : M.mem G S)
    (diag : It_diagram_d I ω α T Q G) (lin : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) :
    Il_history_core0_d S α T Q G := by
  have target {B F : M.Domain} (hF : M.mem F S) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I B F) :
      Fn0_d B S F := fn0_of_function_l kp ⟨fn,dom,fun a ha =>
        ((dom a).mp ha).imp fun _ h => ⟨(rd_entry_transitive_l tr hF h).2,h⟩⟩
  refine_pack ⟨(il_linear0_iff_l Z.1).mpr ⟨diag.order,lin⟩,target qS diag.model_function diag.model_domain,
    target gS diag.map_function diag.map_domain,?_,?_,?_⟩
  · intro i _ c cS ic
    obtain_dep ⟨X,R,m⟩ := diag.models i c ic
    obtain_dep ⟨p,pc,xp⟩ := (kpair_union_l M m.1 X).mpr (.inl rfl)
    obtain_dep ⟨q,qc,rq⟩ := (kpair_union_l M m.1 R).mpr (.inr rfl)
    exact ⟨X,tr p (tr c cS p pc) X xp,R,tr q (tr c cS q qc) R rq,(smdl0_iff_l kp).mpr m⟩
  · exact fun i _ f _ m x _ y _ xy => diag.identity i f (it_map0_iff_l.mp m) x y xy
  · exact fun i _ j _ k _ f _ g _ h _ ij jk ik x _ y _ z _ xy yz =>
      diag.comp i j k f g h (it_map0_iff_l.mp ij) (it_map0_iff_l.mp jk) (it_map0_iff_l.mp ik) x y z xy yz

/-- 在包含原表的共同传递支撑上，有界验证恢复原图的所有初等性、恒等式及复合律。 -/
theorem il_history_diagram0_iff_l {S ω L C P α T Q G W A : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet S) (qS : M.mem Q S) (gS : M.mem G S)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    Il_history_diagram0_d kp S ω L C α T Q G W A ↔
      It_diagram_d I ω α T Q G ∧ (∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) ∧
      Il_history_arrows0_d kp S ω L C α T Q G W A := by
  constructor
  · rintro ⟨core,arrows⟩
    have qf := fn0_function_l kp core.2.1
    have gf := fn0_function_l kp core.2.2.1
    obtain_dep ⟨d,lin⟩ := Il_history_core0_d.read_l Z tr gS core (arrows.read_l Z hw prod ops codes qf.1 gf.1 gf.2.1)
    exact ⟨d,lin,arrows⟩
  · rintro ⟨d,lin,arrows⟩
    exact ⟨il_history_core0_archive_l Z tr qS gS d lin,arrows⟩

end YesMetaZFC.SetTheory.Pmax
