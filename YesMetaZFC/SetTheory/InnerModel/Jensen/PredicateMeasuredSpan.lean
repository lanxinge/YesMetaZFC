import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredAdjunction

/-! # 沿序数列逐点扩张程序壳

固定初段 s 和一个参数 q。第 i 壳由这两者和前 i 个列值生成。
在任意非零长度，壳都是各后继壳的递增并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n s q N i j l A C z x : M.Domain}

section
variable (e : Extensional M)
set_predicate Ra_mseeds_d / ra_mseeds_m (s q N i A) in M using e :=
  ⟪s ⊆ A ∧ q ∈ A ∧ ∀ j ∈ i, ∀ z, rd_entry0_sat_l(j,z,N) → z ∈ A⟫

variable (k : M.Models KP) in
set_predicate Ra_mspan_d / ra_mspan_m (W P n s q N i A) in M using k,k.1 :=
  ⟪Ra_mseeds_d(s,q,N,i,A) ∧ Ra_mclosed_d(W,P,n,A) ∧
    ∀ C, Ra_mseeds_d(s,q,N,i,C) → Ra_mclosed_d(W,P,n,C) → A ⊆ C⟫

end

theoremₛ Ra_mseeds_d.short_l (h : Ra_mseeds_d s q N j A) (ij : M.MemberSubset i j) :
    Ra_mseeds_d s q N i A := ⟨h.1,h.2.1,fun r ri => h.2.2 r (ij r ri)⟩

theoremₛ Ra_mspan_d.mono_l (a : Ra_mspan_d W P n s q N i A)
    (c : Ra_mspan_d W P n s q N j C) (ij : M.MemberSubset i j) : M.MemberSubset A C :=
  a.2.2 _ (c.1.short_l ij) c.2.1

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_measured_m.span_l (seed : Ra_mseeds_d s q N i W) :
    ∃ A, Ra_mspan_d W P n s q N i A := by
  obtainₛ S,read := ⟪x ∈ W | x ∈ s ∨ x = q ∨ ∃ j ∈ i, rd_entry0_sat_l(j,x,N)⟫
  have sub : M.MemberSubset S W := fun x xs => ((read x).mp xs).1
  obtain_dep ⟨A,h⟩ := t.hull_l Z (n := n) sub
  refine ⟨A,⟨fun x xs => h.1 _ ((read x).mpr ⟨seed.1 x xs,.inl xs⟩),
    h.1 _ ((read q).mpr ⟨seed.2.1,.inr (.inl rfl)⟩),fun j ji z jz =>
      h.1 _ ((read z).mpr ⟨seed.2.2 j ji z jz,.inr (.inr ⟨j,ji,jz⟩)⟩)⟩,h.2.1,?_⟩
  intro C c cl
  apply h.2.2 C _ cl
  intro x xs
  rcases ((read x).mp xs).2 with a | rfl | ⟨j,ji,jx⟩
  · exact c.1 x a
  · exact c.2.1
  · exact c.2.2 j ji x jx

theoremₛ Ra_mspan_d.successor_l (nw : M.mem n ω) (ws : M.MemberSubset ω s)
    (fn : Fn0_d l d N) (a : Ra_mspan_d W P n s q N i A)
    (c : Ra_mspan_d W P n s q N j C) (ij : M.SuccessorOf j i)
    (iz : Rd_entry_d i z N) (xc : M.mem x C) :
    ∃ p, M.mem p A ∧ ∃ F, Rd_entry_d n F P ∧ Ra_section_d W F p z x := by
  obtain_dep ⟨D,ad,zd,cl,read⟩ := a.2.1.adjoin_l Z t nw
    (fun y yw => a.1.1 y (ws _ yw)) (t.tall _ (fn.bound_l iz).2)
  have cd : M.MemberSubset C D := by
    refine c.2.2 _ ⟨fun u us => ad _ (a.1.1 u us),ad _ a.1.2.1,?_⟩ cl
    intro u uj w uw
    rcases (ij u).mp uj with ui | eq
    · exact ad _ (a.1.2.2 _ ui _ uw)
    obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact (fn0_function_l k fn).1.2 _ _ _ iz uw ▸ zd
  exact read x (cd x xc)

end YesMetaZFC.SetTheory.InnerModel
