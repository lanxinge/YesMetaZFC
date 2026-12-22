import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramBound
import YesMetaZFC.SetTheory.CountableSelection

/-! # 低表上赋标签和实际嵌入的等价性

在上方逐个选取已有值的标签。在下方只把标签函数与高参数给定的求值图复合。
两次计算使用同一条有界的检验条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}

variable (l : M.Models KP) in
set_predicate Rdg_assign_d / rdg_assign_m (ω U Q E D B R s) in M using l,l.1 :=
  ⟪Fn0_d(U,D,s) ∧ ∀ i ∈ ω, ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U, ∀ t ∈ U,
    ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ h ∈ D,
    rd_entry0_sat_l(u,a,s) → rd_entry0_sat_l(v,b,s) → rd_entry0_sat_l(w,c,s) →
    rd_entry0_sat_l(t,h,s) → Rdg_test_d(Q,E,i,u,v,w,t) → Rdg_read_d(B,R,i,a,b,c,h)⟫

theoremₛ rdg_assign_delta_l {l} (ω U Q E D B R s : Term l) :
    (rdg_assign_m ω U Q E D B R s).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.imp (rdg_test_delta_l ..) (rdg_read_delta_l ..)))))))))))))))

variable (l : M.Models KP) in
set_predicate Rdg_cards_d / rdg_cards_m (U E) in M using l,l.1 :=
  ⟪E ⊆ U ∧ ∀ a ∈ U, a ∈ E ↔ KP.ord0_sat_l(a) ∧ Ra_no_drop_d(a,U)⟫

theoremₛ rdg_cards_delta_l {l} (U E : Term l) : (rdg_cards_m U E).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.conj (KP.ord0_delta_l ..) (ra_no_drop_delta_l ..))))

theoremₛ rdg_cards_iff_l : Rdg_cards_d U E ↔ Ra_card_set_d U E := by
  simp only [Rdg_cards_d,Ra_card_set_d,Ra_card_d,Ra_no_drop_d,Ra_number_d,not_exists,not_and]
  constructor
  · rintro ⟨sub,mark⟩ x
    exact ⟨fun h => ⟨sub x h,(mark x (sub x h)).mp h⟩,fun h => (mark x h.1).mpr h.2⟩
  · intro h
    exact ⟨fun x e => ((h x).mp e).1,fun x xu => (h x).trans (and_iff_right xu)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (tab : Rdg_table_d ω D B R X f P C)
    (cx : Ra_card_set_d X C) (eu : Ra_card_set_d U E)
include Z hw tab cx eu

theoremₛ Rdg_table_d.assign_l (fs : Fn0_d U D s) (comp : Cp0_d U D X s f g)
    (fin : Ra_fin_map_d k U Q X P g) (card : Ra_cards_d U X g) :
    Rdg_assign_d ω U Q E D B R s := by
  have entry {u a} (ua : Rd_entry_d u a s) : ∃ x, Rd_entry_d a x f ∧ Rd_entry_d u x g := by
    obtain_dep ⟨x,_,ax⟩ := tab.1.2.1 a (fs.bound_l ua).2
    exact ⟨x,ax,(comp.value_l fs tab.1 ua).mpr ax⟩
  refine ⟨fs,?_⟩
  intro i iw u _ v _ w _ t _ a _ b _ c _ h _ ua vb wc th test
  obtain_dep ⟨x,ax,ux⟩ := entry ua
  obtain_dep ⟨y,by',vy⟩ := entry vb
  obtain_dep ⟨z,cz,wz⟩ := entry wc
  obtain_dep ⟨r,hr,tr⟩ := entry th
  exact (tab.read_l k iw ax by' cz hr).mpr
    ((rdg_record_iff_l k hw cx eu).mp (fin.record_l k card ux vy wz tr) i iw test)

theoremₛ Rdg_assign_d.evaluate_l (h : Rdg_assign_d ω U Q E D B R s) :
    ∃ g, Cp0_d U D X s f g ∧ Ra_fin_map_d k U Q X P g ∧ Ra_cards_d U X g := by
  obtain_dep ⟨g,comp⟩ := cp0_exists_l k h.1 tab.1
  refine ⟨g,comp,ra_record_map_l k (fn0_function_l k comp.1) ?_⟩
  intro u v w t x y z r ux vy wz tr
  obtain_dep ⟨a,ua,ax⟩ := (comp.entry_l h.1 tab.1).mp ux
  obtain_dep ⟨b,vb,by'⟩ := (comp.entry_l h.1 tab.1).mp vy
  obtain_dep ⟨c,wc,cz⟩ := (comp.entry_l h.1 tab.1).mp wz
  obtain_dep ⟨m,tm,mr⟩ := (comp.entry_l h.1 tab.1).mp tr
  refine (rdg_record_iff_l k hw cx eu).mpr fun i iw test => (tab.read_l k iw ax by' cz mr).mp ?_
  exact h.2 i iw u (h.1.bound_l ua).1 v (h.1.bound_l vb).1 w (h.1.bound_l wc).1 t (h.1.bound_l tm).1
    a (h.1.bound_l ua).2 b (h.1.bound_l vb).2 c (h.1.bound_l wc).2 m (h.1.bound_l tm).2 ua vb wc tm test

theoremₛ Rdg_table_d.labels_l (dc : Dc_d I ω) (small : M.CardinalLessOrEqual I U ω)
    (fin : Ra_fin_map_d k U Q X P g) (card : Ra_cards_d U X g)
    (cover : ∀ u x, Rd_entry_d u x g → ∃ a, Rd_entry_d a x f) :
    ∃ s, Rdg_assign_d ω U Q E D B R s ∧ Cp0_d U D X s f g := by
  obtainₛ T,add := ⟪U ∪ D⟫
  obtainₛ W,rel,read := ⟪u,a ∈ T | ∃ x, rd_entry0_sat_l(u,x,g) ∧ rd_entry0_sat_l(a,x,f)⟫ using I
  obtain_dep ⟨s,fs,pick⟩ := dc_uniformize_countable_l Z hw dc small (Y := D) (R := W) (by
    intro u hu
    obtain_dep ⟨x,_,ux⟩ := fin.inject.1.2.2 u hu
    obtain_dep ⟨a,ax⟩ := cover u x ux
    have ad := (tab.1.bound_l ax).1
    exact ⟨a,ad,(read u a).mpr ⟨(add u).mpr (.inl hu),(add a).mpr (.inr ad),x,ux,ax⟩⟩)
  have comp : Cp0_d U D X s f g := by
    refine ⟨fn0_of_function_l k fin.inject.1,fun u hu => ?_⟩
    obtain_dep ⟨a,ad,ua⟩ := fs.2.1 u hu
    obtain_dep ⟨_,_,x,ux,ax⟩ := (read u a).mp (pick u a ua)
    exact ⟨a,ad,x,(tab.1.bound_l ax).2,ua,ax,ux⟩
  exact ⟨s,tab.assign_l Z hw cx eu fs comp fin card,comp⟩

end YesMetaZFC.SetTheory.InnerModel
