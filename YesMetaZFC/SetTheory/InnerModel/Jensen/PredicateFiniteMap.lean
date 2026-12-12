import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 相对层嵌入的有限检查

在集合语言中检查成员关系、传递界、谓词截迹和有限基运算。后继和极限的
有界初等图自动满足这些检查。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private noncomputable def ra_fin_rud_m {n} (a b c d u v w z : Term n) : Formula 1 n :=
  rd_all_m fun r => .imp (rd_graph_m r a b c d) (rd_graph_m r u v w z)

@[simp] private theorem ra_fin_rud_m_freeClosed {n} (a b c d u v w z : Term n)
    (ha : a.freeSupport = []) (hb : b.freeSupport = []) (hc : c.freeSupport = []) (hd : d.freeSupport = [])
    (hu : u.freeSupport = []) (hv : v.freeSupport = []) (hw : w.freeSupport = []) (hz : z.freeSupport = []) :
    (ra_fin_rud_m a b c d u v w z).FreeClosed :=
  rd_all_closed_l _ fun r => ⟨rd_graph_closed_l r _ _ _ _ ha hb hc hd,rd_graph_closed_l r _ _ _ _ hu hv hw hz⟩

private theorem ra_fin_rud_sat_l (k : M.Models KP) {n} (ρ : Env M n) (a b c d u v w z : Term n) :
    Formula.satisfies ρ (ra_fin_rud_m a b c d u v w z) ↔
      ∀ r, Rd_fun_d r (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) →
        Rd_fun_d r (u.eval ρ) (v.eval ρ) (w.eval ρ) (z.eval ρ) := by
  rw [ra_fin_rud_m,rd_all_sat_l]
  simp only [Formula.satisfies_imp_iff,rd_graph_sat_l k]

variable (k : M.Models KP) in
set_predicate Ra_fin_map0_d / ra_fin_map_m (X A Y B j) in M using k, k.1, (kp_pair_l k) :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(j,X,Y) ∧
    (∀ a b u v, rd_entry0_sat_l(a,u,j) → rd_entry0_sat_l(b,v,j) → (a ∈ b ↔ u ∈ v)) ∧
    (∀ a u, rd_entry0_sat_l(a,u,j) → Formula.satisfies_isTransitive_iff(a) → Formula.satisfies_isTransitive_iff(u)) ∧
    (∀ a b u v, rd_entry0_sat_l(a,u,j) → rd_entry0_sat_l(b,v,j) → Ra_cut_d(A,a,b) → Ra_cut_d(B,u,v)) ∧
    (∀ a b c d u v w z, rd_entry0_sat_l(a,u,j) → rd_entry0_sat_l(b,v,j) → rd_entry0_sat_l(c,w,j) →
      rd_entry0_sat_l(d,z,j) → ra_fin_rud_sat_l(a,b,c,d,u,v,w,z))⟫

structure Ra_fin_map_d (k : M.Models KP) (X A Y B j : M.Domain) : Prop where
  inject : M.IsSetInjectionFromTo (kp_pair_l k) j X Y
  member : ∀ {a b u v}, Rd_entry_d a u j → Rd_entry_d b v j → (M.mem a b ↔ M.mem u v)
  transitive : ∀ {a u}, Rd_entry_d a u j → M.TransitiveSet a → M.TransitiveSet u
  cut : ∀ {a b u v}, Rd_entry_d a u j → Rd_entry_d b v j → Ra_cut_d A a b → Ra_cut_d B u v
  rud : ∀ r {a b c d u v w z}, Rd_entry_d a u j → Rd_entry_d b v j → Rd_entry_d c w j → Rd_entry_d d z j →
    Rd_fun_d r a b c d → Rd_fun_d r u v w z

theorem ra_fin_map_iff_l (k : M.Models KP) {X A Y B j : M.Domain} :
    Ra_fin_map0_d k X A Y B j ↔ Ra_fin_map_d k X A Y B j := by
  constructor
  · rintro ⟨fn,mem,tr,cut,rud⟩
    exact ⟨fn,fun {a b u v} => mem a b u v,fun {a u} => tr a u,fun {a b u v} => cut a b u v,
      fun r {a b c d u v w z} au bv cw dz => rud a b c d u v w z au bv cw dz r⟩
  · intro f
    exact ⟨f.inject,fun _ _ _ _ => f.member,fun _ _ => f.transitive,fun _ _ _ _ => f.cut,
      fun _ _ _ _ _ _ _ _ au bv cw dz r => f.rud r au bv cw dz⟩

theorem Spred_s0map_d.fin_map_l (k : M.Models KP) {c R d S X A Y B j : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (h : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) :
    Ra_fin_map_d k X A Y B j :=
  ⟨h.inject,fun xy uv => h.mem_l k sx sy xy uv,
    fun xy => (h.transitive_l (kp_pair_l k) k sx sy tx ty xy).mp,
    fun xy uv => (h.cut_l (kp_pair_l k) k sx sy tx ty xy uv).mp,
    fun r {_ _ _ _ _ _ _ _} au bv cw dz => (h.rud_l (kp_pair_l k) k sx sy tx ty r au bv cw dz).mp⟩

end YesMetaZFC.SetTheory.InnerModel
