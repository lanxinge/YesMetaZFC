import YesMetaZFC.Model.SetTheory.LevyReflection.SelectionRequests

/-! # 相容关系图的全定义性与指定值域

在 A × V 上搜索图时，把每个输入必须有值以及每个指定输出必须有原像
化为两族要求。还可同时逐项加上其他要求，例如沿树序向上共尾。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}
variable {Φ : List Lr_formula}

set_predicate Dpc_left_d / dpc_left_m (V p x) in M :=
  ⟪∃ y ∈ V, kpair0_sat_l(p,x,y)⟫

set_predicate Dpc_right_d / dpc_right_m (A p y) in M :=
  ⟪∃ x ∈ A, kpair0_sat_l(p,x,y)⟫

private theoremₛ dpc_meet_union_l (add : M.IsUnionOfTwo U D E) :
    Dpc_meet_d U S ↔ Dpc_meet_d D S ∧ Dpc_meet_d E S :=
  ⟨fun h => ⟨fun _ t => h _ ((add _).mpr (.inl t)),fun _ t => h _ ((add _).mpr (.inr t))⟩,
    fun h d t => ((add d).mp t).elim (h.1 d) (h.2 d)⟩

variable (k : M.Models KP) (tr : M.TransitiveSet N)
    (ne : Nonempty {u // M.mem u N}) (l : (rt_model_l N ne).Models KP)
include k tr l
local_alias "I" => kp_pair_l k

theoremₛ rt_graph_requests_l (an : M.mem A N) (vn : M.mem V N) (yn : M.mem Y N)
    (hn : M.mem H N) (prod : M.IsCartesianProduct I H A V) (dn : M.mem D N) :
    ∃ L, M.mem L N ∧ ∀ S, M.MemberSubset S H →
      (Dpc_meet_d L S ↔ Dpc_meet_d D S ∧
        (∀ x, M.mem x A → ∃ y, Rd_entry_d x y S) ∧ ∀ y, M.mem y Y → ∃ x, Rd_entry_d x y S) := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ dpc_left_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (kpair0_delta_l ..) }
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ dpc_right_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (kpair0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => V,fun _ => V⟩
  let η : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have left p x : φ.denote ρ p x ↔ Dpc_left_d V p x := readₛ dpc_left_sat_l (hE := k.1) ..
  have right p y : ψ.denote η p y ↔ Dpc_right_d A p y := readₛ dpc_right_sat_l (hE := k.1) ..
  obtain_dep ⟨B,bn,first⟩ := rt_requests_l k tr ne l hn an φ ρ (fun _ => vn)
  obtain_dep ⟨C,cn,second⟩ := rt_requests_l k tr ne l hn yn ψ η (fun _ => an)
  have cl := rt_rd_closed_l tr ne l k
  obtain_dep ⟨E,en,sum⟩ := cl.union_l k bn cn
  obtain_dep ⟨L,ln,add⟩ := cl.union_l k dn en
  refine ⟨L,ln,fun S sub => ?_⟩
  rw [dpc_meet_union_l add,dpc_meet_union_l sum,first S sub,second S sub]
  have bound {p x y} (ps : M.mem p S) (tag : KPair_d M p x y) : M.mem x A ∧ M.mem y V := by
    obtain_dep ⟨u,ua,v,vv,key⟩ := (prod p).mp (sub p ps)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact ⟨ua,vv⟩
  refine and_congr Iff.rfl (and_congr ⟨?_,?_⟩ ⟨?_,?_⟩)
  · intro meet x xa
    obtain_dep ⟨p,ps,h⟩ := meet x xa
    obtain_dep ⟨y,_,tag⟩ := (left p x).mp h
    exact ⟨y,p,tag,ps⟩
  · intro total x xa
    obtain_dep ⟨y,p,tag,ps⟩ := total x xa
    exact ⟨p,ps,(left p x).mpr ⟨y,(bound ps tag).2,tag⟩⟩
  · intro meet y yy
    obtain_dep ⟨p,ps,h⟩ := meet y yy
    obtain_dep ⟨x,_,tag⟩ := (right p y).mp h
    exact ⟨x,p,tag,ps⟩
  · intro onto y yy
    obtain_dep ⟨x,p,tag,ps⟩ := onto y yy
    exact ⟨p,ps,(right p y).mpr ⟨x,(bound ps tag).1,tag⟩⟩

end YesMetaZFC.SetTheory
