import YesMetaZFC.SetTheory.LargeCardinal.Extender.WordIndex
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 相对源中全部有限元测试的函数表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R d d' f g P x y r V n t h H q p μ E B : M.Domain}
variable {Q U W G Q' q' K : M.Domain}

/-- 测试可以含有任意多种有限元数，空列也在允许之列。 -/
set_predicate Ek_test_d / ek_test_m (ω d V X) in M :=
  ⟪X ∈ V ∧ ∀ t ∈ X, ∃ n ∈ ω, Fn0_d(n,d,t)⟫

set_predicate Ek_tests_d / ek_tests_m (ω d V P) in M :=
  ⟪∀ X, X ∈ P ↔ Ek_test_d(ω,d,V,X)⟫

set_predicate Ek_table_d / ek_table_m (ω d d' V U E) in M :=
  ⟪∃ P Q, Ek_tests_d(ω,d,V,P) ∧ Ek_tests_d(ω,d',U,Q) ∧ Fn0_d(P,Q,E)⟫

set_predicate Ek_comp_d / ek_comp_m (E H G) in M :=
  ⟪∀ X Y, rd_entry0_sat_l(X,Y,G) ↔ ∃ B, rd_entry0_sat_l(X,B,E) ∧ rd_entry0_sat_l(B,Y,H)⟫

theoremₛ Ek_table_d.total_l (e : Ek_table_d ω d d' V U E) (x : Ek_test_d ω d V X) :
    ∃ Y, Rd_entry_d X Y E := by
  haveₛ⟨P,Q,p,_,f⟩ := e
  exact (f.2.1 _ ((p _).mpr x)).imp fun _ h => h.2

theoremₛ Ek_table_d.read_l (e : Ek_table_d ω d d' V U E) (xy : Rd_entry_d X Y E) :
    Ek_test_d ω d V X ∧ Ek_test_d ω d' U Y := by
  haveₛ⟨P,Q,p,q,f⟩ := e
  exact ⟨(p _).mp (f.bound_l xy).1,(q _).mp (f.bound_l xy).2⟩

variable (k : M.Models KP)
include k

theoremₛ Ek_table_d.unique_l (e : Ek_table_d ω d d' V U E)
    (xy : Rd_entry_d X Y E) (xz : Rd_entry_d X B E) : Y = B := by
  haveₛ⟨_,_,_,_,f⟩ := e
  exact (fn0_function_l k f).1.2 _ _ _ xy xz

theoremₛ Ek_table_d.comp_l (first : Ek_table_d ω d d' V U E) (second : Ek_table_d ω d' μ U W H) :
    ∃ G, Ek_table_d ω d μ V W G ∧ Ek_comp_d E H G := by
  haveₛ⟨P,Q,p,q,e⟩ := first
  haveₛ⟨Q',R,q',r,h⟩ := second
  obtain rfl := k.1.eq_of_same_members Q Q' fun y => (q y).trans (q' y).symm
  haveₛ⟨G,g⟩ := cp0_exists_l k e h
  exact ⟨G,⟨P,R,p,r,g.1⟩,fun X Y => g.entry_l e h⟩

omit k in
theoremₛ Ek_test_d.word_l (l : M.Models KP) (space : Fseq_space_d (kp_pair_l l) ω d K) :
    Ek_test_d ω d V X ↔ M.mem X V ∧ M.MemberSubset X K := by
  refine and_congr_right fun _ => ⟨fun h t tx => ?_,fun h t tx => ?_⟩
  · haveₛ⟨n,nw,f⟩ := h t tx
    exact (space _).mpr ⟨n,nw,fn0_function_l l f⟩
  haveₛ⟨n,nw,f⟩ := (space _).mp (h _ tx)
  exact ⟨n,nw,fn0_of_function_l l f⟩

theoremₛ ek_tests_l (ω d V : M.Domain) :
    ∃ P, Ek_tests_d ω d V P := by
  obtainₛ P,read := ⟪X ∈ V | ∀ t ∈ X, ∃ n ∈ ω, Fn0_d(n,d,t)⟫ via₀ k
  exact ⟨P,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
