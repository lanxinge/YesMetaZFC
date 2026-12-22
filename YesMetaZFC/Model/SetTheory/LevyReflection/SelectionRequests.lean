import YesMetaZFC.Model.SetTheory.LevyReflection.Selection
import YesMetaZFC.Model.SetTheory.LevyReflection.Derived
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration

/-! # 传递 KP 模型中的逐项要求

将有界的二元条件在给定矩形上制成关系。按第二个变元取全体纤维，
即得必须命中的集合族，允许空纤维。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}
variable {Φ : List Lr_formula}

variable (k : M.Models KP) (tr : M.TransitiveSet N)
    (ne : Nonempty {u // M.mem u N}) (l : (rt_model_l N ne).Models KP)
include k tr l

theoremₛ rt_delta_rel_l (an : M.mem A N) (bn : M.mem B N)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) N) :
    ∃ R, M.mem R N ∧ ∀ x y, Rd_entry_d x y R ↔ M.mem x A ∧ M.mem y B ∧ φ.denote ρ x y := by
  obtain_dep ⟨P,pn,prod⟩ := ja_prod_l k (rt_rd_closed_l tr ne l k) an bn
  let ψ : Delta0UnarySchema (n+2) := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ.succ.succ) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (φ.delta0.bind_l _))) }
  let η := (ρ.push A).push B
  have sat p : ψ.toUnarySchema.denote η p ↔
      ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M p x y ∧ φ.denote ρ x y := by
    simp only [ψ,η,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l k.1,binary_pred_sat_l]
    rfl
  obtain_dep ⟨R,rn,read⟩ := rt_delta_sep_l tr ne l ψ η (Fin.cases bn (Fin.cases an par)) pn
  refine ⟨R,rn,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨p,key,pr⟩
    obtain_dep ⟨u,ua,v,vb,tag,ok⟩ := (sat p).mp ((read p).mp pr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact ⟨ua,vb,ok⟩
  · rintro ⟨xa,yb,ok⟩
    obtain_dep ⟨p,tag⟩ := (kp_pair_l k).total x y
    exact ⟨p,tag,(read p).mpr ⟨(prod p).mpr ⟨x,xa,y,yb,tag⟩,(sat p).mpr ⟨x,xa,y,yb,tag,ok⟩⟩⟩

set_predicate Dpc_meet_d / dpc_meet_m (D S) in M :=
  ⟪∀ d ∈ D, ∃ x ∈ S, x ∈ d⟫

theoremₛ rt_requests_l (an : M.mem A N) (bn : M.mem B N)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) N) :
    ∃ D, M.mem D N ∧ ∀ S, M.MemberSubset S A →
      (Dpc_meet_d D S ↔ ∀ y, M.mem y B → ∃ x, M.mem x S ∧ φ.denote ρ x y) := by
  obtain_dep ⟨R,rn,rel⟩ := rt_delta_rel_l k tr ne l an bn φ ρ par
  obtain_dep ⟨D,dn,read⟩ := (rt_rd_closed_l tr ne l k).exists_l k .fibers rn bn rn
  refine ⟨D,dn,fun S sub => ⟨?_,?_⟩⟩
  · intro hit y yb
    obtain_dep ⟨V,fib⟩ := rd_fiber_exists_l k R y
    obtain_dep ⟨x,xs,xv⟩ := hit V ((read V).mpr ⟨y,yb,fib⟩)
    exact ⟨x,xs,((rel x y).mp ((fib x).mp xv)).2.2⟩
  · intro answers d dd
    obtain_dep ⟨y,yb,fib⟩ := (read d).mp dd
    obtain_dep ⟨x,xs,ok⟩ := answers y yb
    exact ⟨x,xs,(fib x).mpr ((rel x y).mpr ⟨sub _ xs,yb,ok⟩)⟩

end YesMetaZFC.SetTheory
