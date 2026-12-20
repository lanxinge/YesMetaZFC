import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredChoice

/-! # 无参数函数图的配对、复合与坐标

把参数与实参编成一对，不在程序图中加入任意常量。坐标在非有序对上返回
输入本身，因而整个函数图由运算决定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {U b Y W F G H x a c p y : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_id_graph_d / ra_id_graph_m (W F) in M using e :=
  ⟪Fn0_d(W,W,F) ∧ ∀ x ∈ W, rd_entry0_sat_l(x,x,F)⟫

variable (e : Extensional M) (left : Bool) in
set_predicate Ra_coord_d / ra_coord_m (W p x) in M using e,left :=
  ⟪(∃ y ∈ W, if left then kpair0_sat_l(p,x,y) else kpair0_sat_l(p,y,x)) ∨
    (¬ ri_valid_sat_l(p) ∧ Formula.satisfies_extensionalEq_iff_eq(x,p))⟫

theoremₛ ra_id_graph_delta_l {n} (W F : Term n) : (ra_id_graph_m W F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))

theoremₛ ra_coord_delta_l {n} (left : Bool) (W p x : Term n) : (ra_coord_m left W p x).IsDelta0 := by
  cases left <;> exact .disj (.existsMem _ (kpair0_delta_l ..)) (.conj (.neg (ri_valid_delta_l ..)) (.atom ..))

def Ra_coord_graph_d (left : Bool) (W F : M.Domain) : Prop :=
  Fn0_d W W F ∧ ∀ p x, Rd_entry_d p x F → Ra_coord_d left W p x

variable (e : Extensional M) (left : Bool) in
set_predicate Ra_coord_bounds_d / ra_coord_graph_m (W F) in M using e,left satisfies ra_coord_graph_read_l :=
  ⟪Fn0_d(W,W,F) ∧ ∀ p ∈ W, ∀ x ∈ W, rd_entry0_sat_l(p,x,F) → Ra_coord_d(W,p,x)⟫

theoremₛ ra_coord_graph_delta_l {n} (left : Bool) (W F : Term n) : (ra_coord_graph_m left W F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (ra_coord_delta_l ..))))

theoremₛ ra_coord_graph_sat_l (e : Extensional M) (left : Bool) {n} (ρ : Env M n) (W F : Term n) :
    Formula.satisfies ρ (ra_coord_graph_m left W F) ↔ Ra_coord_graph_d left (W.eval ρ) (F.eval ρ) :=
  (ra_coord_graph_read_l e left ..).trans ra_graph_bounded_l

def Ra_zip_d (W F G H : M.Domain) : Prop :=
  Fn0_d W W H ∧ ∀ x p, Rd_entry_d x p H → ∃ a, M.mem a W ∧ ∃ c, M.mem c W ∧
    Rd_entry_d x a F ∧ Rd_entry_d x c G ∧ KPair_d M p a c

variable (e : Extensional M) in
set_predicate Ra_zip_bounds_d / ra_zip_m (W F G H) in M using e satisfies ra_zip_read_l :=
  ⟪Fn0_d(W,W,H) ∧ ∀ x ∈ W, ∀ p ∈ W, rd_entry0_sat_l(x,p,H) →
    ∃ a ∈ W, ∃ c ∈ W, rd_entry0_sat_l(x,a,F) ∧ rd_entry0_sat_l(x,c,G) ∧ kpair0_sat_l(p,a,c)⟫

theoremₛ ra_zip_delta_l {n} (W F G H : Term n) : (ra_zip_m W F G H).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (kpair0_delta_l ..))))))))

theoremₛ ra_zip_sat_l (e : Extensional M) {n} (ρ : Env M n) (W F G H : Term n) :
    Formula.satisfies ρ (ra_zip_m W F G H) ↔ Ra_zip_d (W.eval ρ) (F.eval ρ) (G.eval ρ) (H.eval ρ) :=
  (ra_zip_read_l e ..).trans ra_graph_bounded_l

theoremₛ Ra_coord_graph_d.value_l {left} (h : Ra_coord_graph_d left W F)
    (pw : M.mem p W) (pair : KPair_d M p x y) :
    Rd_entry_d p (if left then x else y) F := by
  obtain_dep ⟨v,_,pv⟩ := h.1.2.1 p pw
  suffices v = (if left then x else y) from this ▸ pv
  rcases h.2 _ _ pv with ⟨_,_,tag⟩ | ⟨bad,_⟩
  · cases left
    · exact (kpair_injective_l M tag pair).2
    · exact (kpair_injective_l M tag pair).1
  · exact (bad ⟨x,y,pair⟩).elim

theoremₛ Ra_zip_d.value_l (k : M.Models KP) (h : Ra_zip_d W F G H)
    (f : Fn0_d W W F) (g : Fn0_d W W G) (xa : Rd_entry_d x a F) (xc : Rd_entry_d x c G)
    (pair : KPair_d M p a c) : Rd_entry_d x p H := by
  obtain_dep ⟨q,_,xq⟩ := h.1.2.1 x (f.bound_l xa).1
  obtain_dep ⟨_,_,_,_,v,w,tag⟩ := h.2 _ _ xq
  obtain rfl := (fn0_function_l k f).1.2 _ _ _ v xa
  obtain rfl := (fn0_function_l k g).1.2 _ _ _ w xc
  exact kpair_unique_l M k.1 tag pair ▸ xq

theoremₛ Ra_coord_d.unique_l {left} (a : Ra_coord_d left W p x) (b : Ra_coord_d left W p y) :
    x = y := by
  rcases a with ⟨u,_,hit⟩ | ⟨no,rfl⟩ <;> rcases b with ⟨v,_,val⟩ | ⟨out,rfl⟩
  · cases left
    · exact (kpair_injective_l M hit val).2
    · exact (kpair_injective_l M hit val).1
  · exfalso
    cases left
    · exact out ⟨_,_,hit⟩
    · exact out ⟨_,_,hit⟩
  · exfalso
    cases left
    · exact no ⟨_,_,val⟩
    · exact no ⟨_,_,val⟩
  · rfl

namespace Rd_local_d
variable (k : M.Models KP) (h : Rd_local_d W Y)
include k h

theoremₛ id_graph_l : ∃ F, M.mem F Y ∧ Ra_id_graph_d W F := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq .newest (.bound 1)
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => W⟩
  have sat x y : φ.denote ρ y x ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq k.1 ..
  obtain_dep ⟨F,fy,fn,read⟩ := h.function_l k φ ρ (fun i => i.elim0)
    (P := Eq) (fun i y _ _ => sat i y) (fun x xw => ⟨x,xw,rfl⟩)
    (fun _ _ _ _ _ _ a b => a.symm.trans b)
  refine ⟨F,fy,fn,fun x xw => ?_⟩
  obtain_dep ⟨y,_,xy⟩ := fn.2.1 x xw
  exact (read x y xy).symm ▸ xy

theoremₛ coord_l (left : Bool) :
    ∃ F, M.mem F Y ∧ Ra_coord_graph_d left W F := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ[by cases left <;> simp -implicitDefEqProofs [ra_coord_m, Definitional.Formula.FreeClosed]]
      ra_coord_m left (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ .disj (.existsMem _ (by cases left <;> exact kpair0_delta_l ..))
      (.conj (.neg (ri_valid_delta_l ..)) (.atom ..)) }
  let ρ : Env M 1 := ⟨fun _ => W,fun _ => W⟩
  have sat p x : φ.denote ρ x p ↔ Ra_coord_d left W p x := readₛ ra_coord_sat_l k.1 left ..
  exact h.function_l k φ ρ (fun _ => h.self_l k) (P := Ra_coord_d left W)
    (fun i y _ _ => sat i y) (by
    intro p pw
    by_cases pair : Ri_valid_d p
    · obtain_dep ⟨x,y,tag⟩ := pair
      obtain ⟨xw,yw⟩ := tag.mem_l M h.trans pw
      cases left
      · exact ⟨y,yw, .inl ⟨x,xw,tag⟩⟩
      · exact ⟨x,xw, .inl ⟨y,yw,tag⟩⟩
    · exact ⟨p,pw,.inr ⟨pair,rfl⟩⟩) (fun _ _ _ _ _ _ a b => a.unique_l b)

variable (fy : M.mem F Y) (gy : M.mem G Y) (f : Fn0_d W W F) (g : Fn0_d W W G)
include fy gy f g

theoremₛ comp_l :
    ∃ H, M.mem H Y ∧ Cp0_d W W W F G H := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m .newest (.bound 2) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => G)),fun _ => W⟩
  have sat x y : φ.denote ρ y x ↔ ∃ a, M.mem a W ∧ Rd_entry_d x a F ∧ Rd_entry_d a y G := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l k.1]
    rfl
  let P x y := ∃ a, M.mem a W ∧ Rd_entry_d x a F ∧ Rd_entry_d a y G
  have one x y z (_ : M.mem x W) (_ : M.mem y W) (_ : M.mem z W) (l : P x y) (r : P x z) : y = z := by
    obtain_dep ⟨_,_,xa,ay⟩ := l
    obtain_dep ⟨_,_,xb,bz⟩ := r
    obtain rfl := (fn0_function_l k f).1.2 _ _ _ xa xb
    exact (fn0_function_l k g).1.2 _ _ _ ay bz
  obtain_dep ⟨H,hy,fn,read⟩ := h.function_l k φ ρ
    (Fin.cases (h.self_l k) (Fin.cases (h.graph_l k fy f) (fun _ => h.graph_l k gy g)))
    (P := P) (fun x y _ _ => sat x y) (by
    intro x xw
    obtain_dep ⟨a,aw,xa⟩ := f.2.1 x xw
    obtain_dep ⟨y,yw,ay⟩ := g.2.1 a aw
    exact ⟨y,yw,a,aw,xa,ay⟩) one
  refine ⟨H,hy,fn,fun x xw => ?_⟩
  obtain_dep ⟨y,yw,xy⟩ := fn.2.1 x xw
  obtain_dep ⟨a,aw,xa,ay⟩ := read x y xy
  exact ⟨a,aw,y,yw,xa,ay,xy⟩

theoremₛ zip_l : ∃ H, M.mem H Y ∧ Ra_zip_d W F G H := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 5))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 6)) (kpair0_m (.bound 3) (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))) }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => G)),fun _ => W⟩
  have sat x p : φ.denote ρ p x ↔ ∃ a, M.mem a W ∧ ∃ c, M.mem c W ∧
      Rd_entry_d x a F ∧ Rd_entry_d x c G ∧ KPair_d M p a c := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l k.1,kpair0_sat_l k.1]
    rfl
  refine h.function_l k φ ρ
    (Fin.cases (h.self_l k) (Fin.cases (h.graph_l k fy f) (fun _ => h.graph_l k gy g)))
    (P := fun x p => ∃ a, M.mem a W ∧ ∃ c, M.mem c W ∧
      Rd_entry_d x a F ∧ Rd_entry_d x c G ∧ KPair_d M p a c) (fun x y _ _ => sat x y) ?_ ?_
  · intro x xw
    obtain_dep ⟨a,aw,xa⟩ := f.2.1 x xw
    obtain_dep ⟨c,cw,xc⟩ := g.2.1 x xw
    obtain_dep ⟨p,pw,tag⟩ := h.inner.pair_l k aw cw
    exact ⟨p,pw,a,aw,c,cw,xa,xc,tag⟩
  · rintro i p q _ _ _ ⟨_,_,_,_,a,c,left⟩ ⟨_,_,_,_,b,d,right⟩
    obtain rfl := (fn0_function_l k f).1.2 _ _ _ a b
    obtain rfl := (fn0_function_l k g).1.2 _ _ _ c d
    exact kpair_unique_l M k.1 left right

end Rd_local_d

end YesMetaZFC.SetTheory.InnerModel
