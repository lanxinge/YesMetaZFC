import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateEarlySubsets
import YesMetaZFC.SetTheory.Ideal.ClubRowUnion

/-! # 有界部分图的递增并

输入 i 一旦成功，考察所有已经接受 i 的阶段。在这些阶段中都能达到的
序数构成一个有界初段。用所有这样的初段覆盖 θ，就无须另取一张最早成功表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
open Ideal

/-- B 中的图按包含递增，且每一阶段以前出现的整族图都在 U 中。 -/
structure Ra_chain_d (l : M.Models KP) (κ θ U B : M.Domain) : Prop where
  graph : ∀ p, M.mem p B → M.mem p U ∧ M.IsSetFunction (kp_pair_l l) p
  compare : ∀ p q, M.mem p B → M.mem q B → M.MemberSubset p q ∨ M.MemberSubset q p
  history : ∀ p, M.mem p B → ∃ D, M.mem D U ∧ ∀ q, M.mem q D ↔ M.mem q B ∧ M.MemberSubset q p
  cofinal : ∀ x, M.mem x θ → ∃ p, M.mem p B ∧ ∃ i, M.mem i κ ∧ ∃ y, M.mem y θ ∧ Rd_entry_d i y p ∧ M.mem x y

set_predicate Ra_has_d / ra_has_m (θ p i) in M :=
  ⟪∃ y ∈ θ, rd_entry0_sat_l(i,y,p)⟫

set_predicate Ra_reach_d / ra_reach_m (κ θ p z) in M :=
  ⟪∃ j ∈ κ, ∃ w ∈ θ, rd_entry0_sat_l(j,w,p) ∧ z ⊆ w⟫

set_predicate Ra_seen_d / ra_seen_m (κ θ B i z) in M :=
  ⟪(∃ p ∈ B, Ra_has_d(θ,p,i)) ∧ ∀ p ∈ B, Ra_has_d(θ,p,i) → Ra_reach_d(κ,θ,p,z)⟫

theoremₛ ra_seen_delta_l {d} (κ θ B i z : Term d) : (ra_seen_m κ θ B i z).IsDelta0 :=
  .conj (.existsMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.imp (.existsMem _ (rd_entry0_delta_l ..))
      (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.atom ..))))))

private theoremₛ ra_graph_mono_l (sub : M.MemberSubset p q) (e : Rd_entry_d i y p) :
    Rd_entry_d i y q := e.imp fun u a => ⟨a.1,sub u a.2⟩

variable (o : M.IsOrdinal θ) (t : Ra_chain_d k κ θ U B)
include o t

theoremₛ Ra_chain_d.seen_l (pb : M.mem p B) (ik : M.mem i κ) (yt : M.mem y θ)
    (iy : Rd_entry_d i y p) (xy : M.mem x y) : Ra_seen_d κ θ B i x := by
  refine ⟨⟨p,pb,y,yt,iy⟩,?_⟩
  rintro q qb ⟨z,_,iz⟩
  have eq : y = z := by
    rcases t.compare p q pb qb with pq | qp
    · exact (t.graph q qb).2.2 i y z (ra_graph_mono_l pq iy) iz
    · exact (t.graph p pb).2.2 i y z iy (ra_graph_mono_l qp iz)
  exact ⟨i,ik,y,yt,eq.symm ▸ iz,(o.mem yt).transitive x xy⟩

theoremₛ Ra_chain_d.rows_l (ne : ∃ z, M.mem z θ) (bounded : ∀ p, M.mem p B → ∃ v, M.mem v θ ∧
    ∀ i y, M.mem i κ → M.mem y θ → Rd_entry_d i y p → M.mem y v) :
    ∃ P, Oc_rows_d I κ θ P ∧ ∀ i z, M.mem i κ → M.mem z θ →
      (Rd_entry_d i z P ↔ Ra_seen_d κ θ B i z) := by
  obtainₛ V,v := ⟪κ ∪ θ⟫
  obtainₛ P,_rel,edge := ⟪i,z ∈ V | Ra_seen_d(κ,θ,B,i,z)⟫ using I
  have read i z (ik : M.mem i κ) (zt : M.mem z θ) : Rd_entry_d i z P ↔ Ra_seen_d κ θ B i z :=
    (edge i z).trans ⟨fun h => h.2.2,fun h => ⟨(v i).mpr (.inl ik),(v z).mpr (.inr zt),h⟩⟩
  refine ⟨P,⟨?_,?_,?_⟩,read⟩
  · intro i x y ik yt xy iy
    obtain ⟨dom,all'⟩ := (read i y ik yt).mp iy
    refine (read i x ik (o.transitive y yt x xy)).mpr ⟨dom,fun p pb h => ?_⟩
    obtain_dep ⟨j,jk,w,wt,e,yw⟩ := all' p pb h
    exact ⟨j,jk,w,wt,e,fun z zx => yw z ((o.mem yt).transitive x xy z zx)⟩
  · intro i ik
    by_cases used : ∃ p, M.mem p B ∧ Ra_has_d θ p i
    · obtain_dep ⟨p,pb,has⟩ := used
      obtain_dep ⟨d,dt,bd⟩ := bounded p pb
      refine ⟨d,dt,fun id' => ?_⟩
      obtain_dep ⟨j,jk,w,wt,e,dw⟩ := ((read i d ik dt).mp id').2 p pb has
      exact KP.mem_irrefl_d k w (dw w (bd j w jk wt e))
    · obtain_dep ⟨z,zt⟩ := ne
      exact ⟨z,zt,fun iz => used ((read i z ik zt).mp iz).1⟩
  · intro x xt
    obtain_dep ⟨p,pb,i,ik,y,yt,iy,xy⟩ := t.cofinal x xt
    exact ⟨i,ik,(read i x ik xt).mpr (t.seen_l Z o pb ik yt iy xy)⟩

/-- 一旦 p 的输出超过 a，所有尚未普遍达到 a 的输入都能在 p 以前核验。
v 是 p 的一个严格值域界，故在局部公式中可用 v 代替外部的 θ。 -/
theoremₛ Ra_chain_d.local_l (pb : M.mem p B)
    (hist : ∀ q, M.mem q D ↔ M.mem q B ∧ M.MemberSubset q p)
    (vt : M.mem v θ) (bd : ∀ i y, M.mem i κ → M.mem y θ → Rd_entry_d i y p → M.mem y v)
    (high : Ra_reach_d κ θ p a) (ik : M.mem i κ) (miss : ¬ Ra_seen_d κ θ B i a)
    (sub : M.MemberSubset z a) : Ra_seen_d κ θ B i z ↔ Ra_seen_d κ v D i z := by
  have has q (qd : M.mem q D) : Ra_has_d θ q i ↔ Ra_has_d v q i := by
    refine ⟨fun h => h.imp fun y e => ⟨bd i y ik e.1 (ra_graph_mono_l ((hist q).mp qd).2 e.2),e.2⟩,
      fun h => h.imp fun y e => ⟨o.transitive v vt y e.1,e.2⟩⟩
  have up {q} (pq : M.MemberSubset p q) : Ra_reach_d κ θ q a := by
    obtain_dep ⟨j,jk,w,wt,jw,aw⟩ := high
    exact ⟨j,jk,w,wt,ra_graph_mono_l pq jw,aw⟩
  constructor
  · rintro ⟨dom,all'⟩
    refine ⟨?_,fun q qd qi => ?_⟩
    · apply Classical.byContradiction
      intro none
      apply miss
      refine ⟨dom,fun q qb qi => ?_⟩
      rcases t.compare p q pb qb with pq | qp
      · exact up pq
      · have qd := (hist q).mpr ⟨qb,qp⟩
        exact (none ⟨q,qd,(has q qd).mp qi⟩).elim
    · obtain ⟨qb,qp⟩ := (hist q).mp qd
      obtain_dep ⟨j,jk,w,wt,jw,zw⟩ := all' q qb ((has q qd).mpr qi)
      exact ⟨j,jk,w,bd j w jk wt (ra_graph_mono_l qp jw),jw,zw⟩
  · rintro ⟨⟨r,rd,ri⟩,all'⟩
    refine ⟨⟨r,((hist r).mp rd).1,(has r rd).mpr ri⟩,fun q qb qi => ?_⟩
    rcases t.compare p q pb qb with pq | qp
    · obtain_dep ⟨j,jk,w,wt,jw,aw⟩ := up pq
      exact ⟨j,jk,w,wt,jw,fun x xz => aw x (sub x xz)⟩
    · have qd := (hist q).mpr ⟨qb,qp⟩
      obtain_dep ⟨j,jk,w,wv,jw,zw⟩ := all' q qd ((has q qd).mp qi)
      exact ⟨j,jk,w,o.transitive v vt w wv,jw,zw⟩

end YesMetaZFC.SetTheory.InnerModel
