import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramTest

/-! # 有限基关系表的有界读法

四个标签先两两成对，再带上检验号。B 是标签域的平方。
表中不存放实际代表、值域或外部谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}

set_predicate Rdg_key_d / rdg_key_m (B p i a b c h) in M :=
  ⟪∃ u ∈ B, ∃ v ∈ B, kpair0_sat_l(u,a,b) ∧ kpair0_sat_l(v,c,h) ∧ rd_triple0_sat_l(p,i,u,v)⟫

theoremₛ rdg_key_delta_l {l} (B p i a b c h : Term l) : (rdg_key_m B p i a b c h).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..))))

theoremₛ Rdg_key_d.unique_l (first : Rdg_key_d B p i a b c h) (next : Rdg_key_d B p j x y z t) :
    i = j ∧ a = x ∧ b = y ∧ c = z ∧ h = t := by
  obtain_dep ⟨_,_,_,_,ab,ch,tag⟩ := first
  obtain_dep ⟨_,_,_,_,xy,zt,code⟩ := next
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  chaseₛ

set_predicate Rdg_read_d / rdg_read_m (B R i a b c h) in M :=
  ⟪∃ p ∈ R, Rdg_key_d(B,p,i,a,b,c,h)⟫

theoremₛ rdg_read_delta_l {l} (B R i a b c h : Term l) : (rdg_read_m B R i a b c h).IsDelta0 :=
  .existsMem _ (rdg_key_delta_l ..)

variable (l : M.Models KP) in
set_predicate Rdg_eval_d / rdg_eval_m (T f P C i a b c h) in M using l,l.1 :=
  ⟪∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, ∃ t ∈ T, rd_entry0_sat_l(a,x,f) ∧ rd_entry0_sat_l(b,y,f) ∧
    rd_entry0_sat_l(c,z,f) ∧ rd_entry0_sat_l(h,t,f) ∧ Rdg_test_d(P,C,i,x,y,z,t)⟫

theoremₛ rdg_eval_delta_l {l} (T f P C i a b c h : Term l) :
    (rdg_eval_m T f P C i a b c h).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (rdg_test_delta_l ..))))))))

variable (l : M.Models KP) in
set_predicate Rdg_table_d / rdg_table_m (ω D B R T f P C) in M using l,l.1 :=
  ⟪Fn0_d(D,T,f) ∧ ∀ i ∈ ω, ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ h ∈ D,
    Rdg_read_d(B,R,i,a,b,c,h) ↔ Rdg_eval_d(T,f,P,C,i,a,b,c,h)⟫

theoremₛ rdg_table_delta_l {l} (ω D B R T f P C : Term l) :
    (rdg_table_m ω D B R T f P C).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.iff (rdg_read_delta_l ..) (rdg_eval_delta_l ..)))))))

theoremₛ Rdg_table_d.read_l (k : M.Models KP) (tab : Rdg_table_d ω D B R T f P C)
    (iw : M.mem i ω) (ax : Rd_entry_d a x f) (by' : Rd_entry_d b y f)
    (cz : Rd_entry_d c z f) (ht : Rd_entry_d h t f) :
    Rdg_read_d B R i a b c h ↔ Rdg_test_d P C i x y z t := by
  have fn := fn0_function_l k tab.1
  obtain ⟨ad,xt⟩ := tab.1.bound_l ax
  obtain ⟨bd,yt⟩ := tab.1.bound_l by'
  obtain ⟨cd,zt⟩ := tab.1.bound_l cz
  obtain ⟨hd,tt⟩ := tab.1.bound_l ht
  refine (tab.2 _ iw _ ad _ bd _ cd _ hd).trans ⟨?_,fun ok =>
    ⟨x,xt,y,yt,z,zt,t,tt,ax,by',cz,ht,ok⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,a',b',c',h',ok⟩
  obtain rfl := fn.1.2 _ _ _ ax a'
  obtain rfl := fn.1.2 _ _ _ by' b'
  obtain rfl := fn.1.2 _ _ _ cz c'
  obtain rfl := fn.1.2 _ _ _ ht h'
  exact ok

end YesMetaZFC.SetTheory.InnerModel
