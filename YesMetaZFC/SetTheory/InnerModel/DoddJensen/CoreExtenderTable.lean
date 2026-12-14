import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWindow
import YesMetaZFC.Model.SetTheory.LevyReflection.Derived

/-! # 比较矩阵在小壳和目标中的同步读取

即使下降函数的值域很高，两个函数间的全部逐点比较也只需要指标方块上的关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ν δ α β B j r s f g F G U V E H R S ξ η θ τ P Q T A D : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

section
variable (a : Extensional M)
private set_predicate Dj_less_pair_d / dj_less_pair_m (κ α f g p) in M using a :=
  ⟪∃ i ∈ κ, ∃ l ∈ κ, kpair0_sat_l(p,i,l) ∧ ∃ x ∈ α, ∃ y ∈ α,
    rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(l,y,g) ∧ x ∈ y⟫

private set_predicate Dj_less_table_d / dj_less_table_m (κ α f g R) in M using a :=
  ⟪(∀ p ∈ R, ∃ i ∈ κ, ∃ l ∈ κ, kpair0_sat_l(p,i,l)) ∧
    ∀ i ∈ κ, ∀ l ∈ κ, rd_entry0_sat_l(i,l,R) ↔ ∃ x ∈ α, ∃ y ∈ α,
      rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(l,y,g) ∧ x ∈ y⟫
end

private theoremₛ dj_less_pair_delta_l {n} (κ α f g p : Term n) :
    (dj_less_pair_m κ α f g p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))

private theoremₛ dj_less_table_delta_l {n} (κ α f g R : Term n) :
    (dj_less_table_m κ α f g R).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))))

private theoremₛ Dj_less_table_d.read_l (tab : Dj_less_table_d κ α f g R)
    (fn : Fn0_d κ α f) (gn : Fn0_d κ α g) :
    ∀ i, M.mem i κ → ∀ l, M.mem l κ → (Rd_entry_d i l R ↔ Dj_apply_d f g M.mem i l) := by
  intro i ik l lk
  refine (tab.2 i ik l lk).trans ⟨?_,?_⟩
  · rintro ⟨x,_,y,_,rest⟩
    exact ⟨x,y,rest⟩
  · rintro ⟨x,y,ix,ly,xy⟩
    exact ⟨x,(fn.bound_l ix).2,y,(gn.bound_l ly).2,ix,ly,xy⟩

variable (hw : M.IsOmega ω) (m : Lr_map_d k ω B j [])
include hw m

private theoremₛ dj_table_image_l (kn : Rd_entry_d κ ν j) (ab : Rd_entry_d α β j)
    (ff : Rd_entry_d f F j) (gg : Rd_entry_d g G j) :
    ∃ R S, Rd_entry_d R S j ∧ Dj_less_table_d κ α f g R ∧ Dj_less_table_d ν β F G S := by
  have l := (KPi.models_iff_l.mp m.native).1
  have cl := rt_rd_closed_l m.trans m.ne_l l k
  obtain_dep ⟨Q,qb,sq⟩ := ja_prod_l k cl (m.src_l kn) (m.src_l kn)
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ dj_less_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ dj_less_pair_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases κ (Fin.cases α (Fin.cases f (fun _ => g))),fun _ => κ⟩
  have sat p : φ.denote ρ p ↔ Dj_less_pair_d κ α f g p := readₛ dj_less_pair_sat_l Z.1 ..
  obtain_dep ⟨R,rb,cut⟩ := rt_delta_sep_l m.trans m.ne_l l φ ρ
    (Fin.cases (m.src_l kn) (Fin.cases (m.src_l ab) (Fin.cases (m.src_l ff) (fun _ => m.src_l gg)))) qb
  have table : Dj_less_table_d κ α f g R := by
    refine ⟨fun p pr => (sq p).mp ((cut p).mp pr).1,fun i ik u uk => ⟨?_,?_⟩⟩
    · rintro ⟨p,pair,pr⟩
      obtain_dep ⟨x,_,y,_,tag,rest⟩ := (sat p).mp ((cut p).mp pr).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact rest
    · intro val
      obtain_dep ⟨p,pair⟩ := I.total i u
      exact ⟨p,pair,(cut p).mpr ⟨(sq p).mpr ⟨i,ik,u,uk,pair⟩,(sat p).mpr ⟨i,ik,u,uk,pair,val⟩⟩⟩
  obtain_dep ⟨S,rs⟩ := m.value_l rb
  let ψ := dj_less_table_m (.newest : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  let σ (a b c d t : M.Domain) : Env M 5 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => t)))),fun _ => a⟩
  have read a b c d t : Formula.satisfies (σ a b c d t) ψ ↔ Dj_less_table_d a b c d t :=
    dj_less_table_sat_l Z.1 ..
  have eq := m.delta_l Z hw ψ (by simp -implicitDefEqProofs [ψ]) (dj_less_table_delta_l ..)
    (σ κ α f g R) (σ ν β F G S) (Fin.cases kn (Fin.cases ab (Fin.cases ff (Fin.cases gg (fun _ => rs)))))
  exact ⟨R,S,rs,table,(read ν β F G S).mp (eq.mp ((read κ α f g R).mpr table))⟩

/-- κ 和 ν 处的两张图在坍塌对应的二元关系上给出同一个像。 -/
def Dj_compatible_d (p : M.Models KP) (ν r s j : M.Domain) : Prop :=
  ∀ ⦃R S⦄, Rd_entry_d R S j → M.IsSetRelationOn (kp_pair_l p) S ν →
    ∃ T, Rd_entry_d R T r ∧ Rd_entry_d S T s

theoremₛ Dj_compatible_d.compare_l .. (left : Dj_frame_d k κ E δ D r)
    (right : Dj_frame_d k ν H δ A s) (match' : Dj_compatible_d k ν r s j)
    (kn) (ab) (ff) (gg) (fn : Fn0_d ν β F) (gn : Fn0_d ν β G)
    (xd : M.mem ξ δ) (yd : M.mem η δ) :
    Dj_term_lt_d κ r f ξ g η ↔ Dj_term_lt_d ν s F ξ G η := by
  obtain_dep ⟨R,S,rs,lo,hi⟩ := dj_table_image_l Z hw m kn ab ff gg
  have rel : M.IsSetRelationOn I S ν := by
    constructor
    · intro x xs
      obtain_dep ⟨i,_,l,_,pair⟩ := hi.1 x xs
      exact ⟨i,l,pair⟩
    · rintro i l ⟨x,pair,xs⟩
      obtain_dep ⟨u,hu,v,hv,tag⟩ := hi.1 x xs
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact ⟨hu,hv⟩
  obtain_dep ⟨T,rt,st⟩ := match' rs rel
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have fa := (map.function_l Z hw m.trans tr src dst kn ab ff).mpr fn
  have ga := (map.function_l Z hw m.trans tr src dst kn ab gg).mpr gn
  exact (left.read_l Z xd yd rt (lo.read_l fa ga)).trans
    (right.read_l Z xd yd st (hi.read_l fn gn)).symm

end YesMetaZFC.SetTheory.InnerModel
