import YesMetaZFC.SetTheory.Descriptive.Selection.Stability

/-! # 相容选择的部分解

相容关系 R 不要求事先自反或对称，检验时包含对角和两个方向。
候选族只需能在相容时补进单个点。这个条件有界，
传递坍塌内部的候选族对外部的任何完整解同样够用。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}

set_predicate Dpc_clique_d / dpc_clique_m (A R p) in M :=
  ⟪p ⊆ A ∧ ∀ x ∈ p, ∀ y ∈ p, rd_entry0_sat_l(x,y,R)⟫

theoremₛ dpc_clique_delta_l {n} (A R p : Term n) : (dpc_clique_m A R p).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.forallMem _ (rd_entry0_delta_l ..)))

set_predicate Dpc_select_d / dpc_select_m (A R D S) in M :=
  ⟪Dpc_clique_d(A,R,S) ∧ ∀ d ∈ D, ∃ x ∈ S, x ∈ d⟫

theoremₛ dpc_select_delta_l {n} (A R D S : Term n) : (dpc_select_m A R D S).IsDelta0 :=
  .conj (dpc_clique_delta_l ..) (.forallMem _ (.existsMem _ (.mem ..)))

set_predicate Dpc_add_d / dpc_add_m (R p x) in M :=
  ⟪rd_entry0_sat_l(x,x,R) ∧ ∀ y ∈ p, rd_entry0_sat_l(x,y,R) ∧ rd_entry0_sat_l(y,x,R)⟫

theoremₛ dpc_add_delta_l {n} (R p x : Term n) : (dpc_add_m R p x).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.forallMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

set_predicate Dpc_pool_d / dpc_pool_m (A R P) in M :=
  ⟪(∃ p ∈ P, ∀ x ∈ p, x ∉ p) ∧
    ∀ p ∈ P, Dpc_clique_d(A,R,p) ∧ ∀ x ∈ A, Dpc_add_d(R,p,x) →
      ∃ q ∈ P, p ⊆ q ∧ x ∈ q ∧ ∀ y ∈ q, y ∈ p ∨ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

theoremₛ dpc_pool_delta_l {n} (A R P : Term n) : (dpc_pool_m A R P).IsDelta0 :=
  .conj (.existsMem _ (.forallMem _ (.neg (.mem ..))))
    (.forallMem _ (.conj (dpc_clique_delta_l ..) (.forallMem _ (.imp (dpc_add_delta_l ..)
      (.existsMem _ (.conj (.atom ..) (.conj (.mem ..) (.forallMem _ (.disj (.mem ..) (.atom ..))))))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ dpc_pool_l (A R : M.Domain) : ∃ P, Dpc_pool_d A R P := by
  obtainₛ B,pow := ⟪𝒫(A)⟫
  obtainₛ P,read := ⟪p ∈ B | Dpc_clique_d(A,R,p)⟫
  have take {p} (cl : Dpc_clique_d A R p) := (read p).mpr ⟨(pow p).mpr cl.1,cl⟩
  obtain_dep ⟨o,empty⟩ := KP.exists_empty k
  refine ⟨P,⟨o,take ⟨fun _ h => (empty _ h).elim,fun _ h => (empty _ h).elim⟩,fun x _ => empty x⟩,?_⟩
  intro p hp
  have cl := ((read p).mp hp).2
  refine ⟨cl,fun x xa ok => ?_⟩
  obtainₛ q,add := ⟪p ∪ {x}⟫
  refine ⟨q,take ⟨fun y h => ((add y).mp h).elim (cl.1 y) (fun e => e.symm ▸ xa),?_⟩,
    fun y h => (add y).mpr (.inl h),(add x).mpr (.inr rfl),fun y h => (add y).mp h⟩
  intro y yq z zq
  rcases (add y).mp yq with yp | rfl <;> rcases (add z).mp zq with zp | eq
  · exact cl.2 _ yp _ zp
  · exact eq.symm ▸ (ok.2 _ yp).2
  · exact (ok.2 _ zp).1
  · subst z
    exact ok.1

theoremₛ Dpc_select_d.extend_l (h : Dpc_select_d A R D S) (pool : Dpc_pool_d A R P)
    (pp : M.mem p P) (ps : M.MemberSubset p S) (xs : M.mem x S) :
    ∃ q, M.mem q P ∧ M.MemberSubset q S ∧ M.MemberSubset p q ∧ M.mem x q := by
  have ok : Dpc_add_d R p x :=
    ⟨h.1.2 _ xs _ xs,fun _ hy => ⟨h.1.2 _ xs _ (ps _ hy),h.1.2 _ (ps _ hy) _ xs⟩⟩
  obtain_dep ⟨q,qp,pq,xq,sub⟩ := (pool.2 p pp).2 x (h.1.1 _ xs) ok
  exact ⟨q,qp,fun y yq => (sub y yq).elim (ps y) (fun e => e.symm ▸ xs),pq,xq⟩

theoremₛ Dpc_select_d.survive_l (k : M.Models KP) (h : Dpc_select_d A R D S)
    (pool : Dpc_pool_d A R P) (hist : Dpc_kernel_d P D U α B F)
    (pp : M.mem p P) (ps : M.MemberSubset p S) : M.mem p U := by
  obtainₛ G,read := ⟪q ∈ P | q ⊆ S⟫ via₀ k
  refine hist.greatest_l k (G := G) (fun _ hy => ((read _).mp hy).1) ?_ p ((read p).mpr ⟨pp,ps⟩)
  intro q qg d dd
  obtain ⟨qp,qs⟩ := (read q).mp qg
  obtain_dep ⟨x,xs,xd⟩ := h.2 _ dd
  obtain_dep ⟨r,rp,rs,qr,xr⟩ := h.extend_l pool qp qs xs
  exact ⟨r,(read _).mpr ⟨rp,rs⟩,qr,x,xr,xd⟩

end YesMetaZFC.SetTheory.Descriptive
