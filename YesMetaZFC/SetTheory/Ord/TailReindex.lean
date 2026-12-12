import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 序数尾段的实际重新编号

把区间 `[δ,α)` 的成员良序作规范坍塌，反向图就是新的阶段编号。
区间没有跳过其内部的任何序数，所以保留后继，并在每个非零极限处共尾。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

structure Ot_reindex_d (I : 𝒞.Interpretation M) (α δ β f : M.Domain) : Prop where
  ordinal : M.IsOrdinal β
  inject : M.IsSetInjectionFromTo I f β α
  range : ∀ x, (∃ i, M.PairMember I i x f) ↔ M.mem x α ∧ (δ = x ∨ M.mem δ x)
  order : ∀ i j x y, M.PairMember I i x f → M.PairMember I j y f → (M.mem i j ↔ M.mem x y)

theorem ot_reindex_exists_l (Z : M.Models ZF) (I : 𝒞.Interpretation M) {α δ : M.Domain}
    (oa : M.IsOrdinal α) : ∃ β f, Ot_reindex_d I α δ β f := by
  let k := ZF.modelsKP Z
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .disj (Formula.extensionalEq (.bound 1) .newest) (.mem (.bound 1) .newest)
    delta0 := deltaₛ .disj (.atom ..) (.mem ..) }
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  obtain_dep ⟨B,hB⟩ := KP.separation_exists_d k φ ρ α
  have mem x : M.mem x B ↔ M.mem x α ∧ (δ = x ∨ M.mem δ x) := by
    refine (hB x).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_read,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let ψ : BinarySchema 0 := { code := closedₛ .mem (.bound 1) .newest }
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => α⟩
  obtain_dep ⟨R,rR,hR⟩ := ZF.exists_setRelationOn_of_denote Z I ψ σ B
  have rel i j : M.PairMember I i j R ↔ M.mem i B ∧ M.mem j B ∧ M.mem i j := by
    refine (hR i j).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [ψ,schema_read,Formula.satisfies_mem_iff]
    rfl
  have sub x (xB : M.mem x B) := ((mem x).mp xB).1
  have order : M.IsSetCodedWellOrder I R B := by
    refine ⟨⟨rR.1,⟨fun x _ xx => KP.mem_irrefl_d k x ((rel x x).mp xx).2.2,?_⟩,?_⟩,?_⟩
    · intro x hx y hy z hz xy yz
      exact (rel x z).mpr ⟨hx,hz,(oa.mem (sub z hz)).transitive y ((rel y z).mp yz).2.2 x ((rel x y).mp xy).2.2⟩
    · intro x hx y hy
      rcases oa.compare_eq_l Z.1 (sub x hx) (sub y hy) with rfl | xy | yx
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr (.inl ((rel x y).mpr ⟨hx,hy,xy⟩))
      · exact .inr (.inr ((rel y x).mpr ⟨hy,hx,yx⟩))
    · intro C hC hn
      obtain_dep ⟨x,hx,least⟩ := oa.least_eq_l Z.1 (fun y hy => sub y (hC y hy)) hn
      exact ⟨x,hx,fun y hy => (least y hy).elim (fun e => .inl (e ▸ fun _ => Iff.rfl))
        (fun xy => .inr ((rel x y).mpr ⟨hC x hx,hC y hy,xy⟩))⟩
  obtain_dep ⟨β,hβ,_⟩ := ZF.wellOrderType_existsUnique Z I order
  have ob := hβ.isOrdinal Z I order
  obtain_dep ⟨g,hg,ran⟩ := hβ
  have fn : M.IsSetFunctionFromTo I g B β :=
    ⟨hg.1,hg.2.1,fun x hx => ((hg.2.1 x).mp hx).imp fun i xi => ⟨(ran i).mpr ⟨x,xi⟩,xi⟩⟩
  have bij : M.IsSetBijectionFromTo I g B β :=
    ⟨⟨fn,hg.isSetInjective Z I order⟩,fun i hi => ((ran i).mp hi).imp fun x xi => ⟨fn.input_mem_of_pairMember xi,xi⟩⟩
  obtain_dep ⟨f,hf,rev⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have range x : (∃ i, M.PairMember I i x f) ↔ M.mem x B :=
    ⟨fun ⟨i,ix⟩ => hf.1.1.output_mem_of_pairMember ix,fun hx => (hf.2 x hx).imp fun _ h => h.2⟩
  have ff : M.IsSetFunctionFromTo I f β α :=
    ⟨hf.1.1.1,hf.1.1.2.1,fun i hi => (hf.1.1.2.2 i hi).imp fun x hx => ⟨sub x hx.1,hx.2⟩⟩
  exact ⟨β,f,ob,⟨ff,hf.1.2⟩,fun x => (range x).trans (mem x),fun i j x y ix jy =>
    (hg.relation_iff_mem Z I order ((rev i x).mp ix) ((rev j y).mp jy)).symm.trans
      ((rel x y).trans ((and_iff_right (hf.1.1.output_mem_of_pairMember ix)).trans
        (and_iff_right (hf.1.1.output_mem_of_pairMember jy))))⟩

theorem Ot_reindex_d.root_l {I : 𝒞.Interpretation M} {α δ β f z x : M.Domain}
    (h : Ot_reindex_d I α δ β f) (δα : M.mem δ α) (zero : ∀ i, ¬ M.mem i z)
    (zx : M.PairMember I z x f) : δ = x := by
  rcases ((h.range x).mp ⟨z,zx⟩).2 with eq | lt
  · exact eq
  · obtain_dep ⟨i,iδ⟩ := (h.range δ).mpr ⟨δα,.inl rfl⟩
    exact (zero i ((h.order i z δ x iδ zx).mpr lt)).elim

theorem Ot_reindex_d.successor_l (Z : M.Models ZF) {I : 𝒞.Interpretation M} {α δ β f i j x y : M.Domain}
    (h : Ot_reindex_d I α δ β f) (oa : M.IsOrdinal α) (s : M.SuccessorOf j i)
    (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) : M.SuccessorOf y x := by
  have yα := h.inject.1.output_mem_of_pairMember jy
  have xy := (h.order i j x y ix jy).mp s.predecessor_mem
  have oy := oa.mem yα
  intro t
  constructor
  · intro ty
    rcases oy.compare_eq_l Z.1 ty xy with e | tx | xt
    · exact .inr (e ▸ fun _ => Iff.rfl)
    · exact .inl tx
    · have δt : M.mem δ t := ((h.range x).mp ⟨i,ix⟩).2.elim (fun e => e.symm ▸ xt) ((oy.mem ty).transitive x xt δ)
      obtain_dep ⟨l,lt⟩ := (h.range t).mpr ⟨oa.transitive y yα t ty,.inr δt⟩
      have il := (h.order i l x t ix lt).mpr xt
      rcases (s l).mp ((h.order l j t y lt jy).mpr ty) with li | e
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l ((h.ordinal.mem (h.inject.1.input_mem_of_pairMember lt)).transitive i il l li)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members l i e ▸ il)).elim
  · rintro (tx | e)
    · balance [oy.transitive]
    · exact Z.1.eq_of_same_members t x e ▸ xy

/-- 极限以前的新编号在旧极限以前共尾。 -/
theorem Ot_reindex_d.limit_l (k : M.Models KP) {I : 𝒞.Interpretation M} {α δ β f j y : M.Domain}
    (h : Ot_reindex_d I α δ β f) (oa : M.IsOrdinal α) (lim : M.IsLimitOrdinal j) (jy : M.PairMember I j y f) :
    M.IsLimitOrdinal y ∧ ∀ x, M.mem x y → ∃ i a, M.mem i j ∧ M.PairMember I i a f ∧ M.mem x a := by
  have yα := h.inject.1.output_mem_of_pairMember jy
  have oy := oa.mem yα
  have sub := h.ordinal.transitive j (h.inject.1.input_mem_of_pairMember jy)
  obtain_dep ⟨i,hi⟩ := lim.2.1
  obtain_dep ⟨a,_,ia⟩ := h.inject.1.2.2 i (sub i hi)
  have ay := (h.order i j a y ia jy).mp hi
  have above x (xy : M.mem x y) : ∃ l b, M.mem l j ∧ M.PairMember I l b f ∧ M.mem x b := by
    have move {l} (hl : M.mem l j) (lx : M.PairMember I l x f) :
        ∃ v b, M.mem v j ∧ M.PairMember I v b f ∧ M.mem x b := by
      obtain_dep ⟨v,hv,lv⟩ := lim.2.2 l hl
      obtain_dep ⟨b,_,vb⟩ := h.inject.1.2.2 v (sub v hv)
      exact ⟨v,b,hv,vb,(h.order l v x b lx vb).mp lv⟩
    rcases oy.compare_eq_l k.1 xy ay with eq | xa | ax
    · exact move hi (eq.symm ▸ ia)
    · exact ⟨i,a,hi,ia,xa⟩
    · have δx : M.mem δ x := ((h.range a).mp ⟨i,ia⟩).2.elim (fun e => e.symm ▸ ax) ((oy.mem xy).transitive a ax δ)
      obtain_dep ⟨l,lx⟩ := (h.range x).mpr ⟨oa.transitive y yα x xy,.inr δx⟩
      exact move ((h.order l j x y lx jy).mpr xy) lx
  exact ⟨⟨oy,⟨a,ay⟩,fun x hx => (above x hx).elim fun l ⟨b,hl,lb,xb⟩ => ⟨b,(h.order l j b y lb jy).mp hl,xb⟩⟩,above⟩

end YesMetaZFC.SetTheory
