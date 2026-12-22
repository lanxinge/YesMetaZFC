import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameRecognition
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameDomain
import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation

/-! # 在被动结构的名字上识别合法扩张子测试

使用 ω 和 d 的两个名字，检查序列元数与测试集的每个成员。
原结构的高度 β 仍只通过层内量化序数来读取。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

set_predicate Eg_valid_d / eg_valid_m (ω d β a x) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, Co_inj0_d(n,β,a) ∧ Eg_arity_d(d,n,x)⟫

variable (l₀ : M.Models KP) in
private set_predicate Eg_valid_at_d / eg_valid_at_m (ω d ξ a x) in M using l₀,l₀.1 :=
  ⟪KP.ord0_sat_l(ξ) ∧ Eg_valid_d(ω,d,ξ,a,x)⟫

private theoremₛ eg_valid_at_delta_l {l₀} (ω d ξ a x : Term l₀) :
    (eg_valid_at_m ω d ξ a x).IsDelta0 :=
  .conj (KP.ord0_delta_l ..) (.existsMem _ (.conj (co_inj0_delta_l ..) (.forallMem _ (fn0_delta_l ..))))

variable {N : Structure.{u}} {l₀ : Nat} {σ : Env N l₀} {D₀ : UnarySchema l₀} {G₀ : BinarySchema l₀}
    {name : N.Domain → M.Domain → Prop} {i₀ i₁ : N.Domain} (dst : Spred_d I c X Q S)
local_alias "U" => smdl_structure_l I (R := S) dst.1.2.1
variable (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => name p x.val))
    (tx : M.TransitiveSet X) (wx : M.mem ω X) (dx : M.mem d X) (iw : name i₀ ω) (id' : name i₁ d)
include read tx wx dx iw id'

theoremₛ eg_tuple_formula_l :
    ∃ φ : UnarySchema (l₀+2), ∀ (p : N.Domain) (s : M.Domain), M.mem s X → name p s →
      (φ.denote ((σ.push i₁).push i₀) p ↔ Eg_tuple_d ω d s) := by
  let body : Formula 1 3 := eg_tuple_m (.bound 1) (.bound 2) .newest
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  obtain_dep ⟨q,cq,holds⟩ := read.truth_l (pr_base_m body) (pr_base_closed_l _ closed)
  refine ⟨⟨closedₛ[cq] q⟩,fun p s sx ps => ?_⟩
  let v : Fin 3 → N.Domain := Fin.cases p (Fin.cases i₀ (fun _ => i₁))
  let η : Env U 3 := ⟨fun i => [⟨s,sx⟩,⟨ω,wx⟩,⟨d,dx⟩].get i,fun _ => ⟨s,sx⟩⟩
  simp only [schema_read]
  refine (holds v η
    (Fin.cases ps (Fin.cases iw (Fin.cases id' (fun i => i.elim0))))).trans ?_
  apply (pr_base_sat_l I k dst tx η body (eg_tuple_delta_l ..)).trans
  exact eg_tuple_sat_l Z.1 ..

theoremₛ eg_valid_formula_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (ht : Ra_height_d β X) :
    ∃ φ : BinarySchema (l₀+2), ∀ (p t : N.Domain) (a x : M.Domain),
      M.mem a X → M.mem x X → name p a → name t x →
      (φ.denote ((σ.push i₁).push i₀) p t ↔ Eg_valid_d ω d β a x) := by
  let body : Formula 1 5 := eg_valid_at_m (.bound 3) (.bound 4) .newest (.bound 2) (.bound 1)
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  obtain_dep ⟨q,cq,holds⟩ := read.truth_l (.existsE (pr_base_m body)) (pr_base_closed_l _ closed)
  refine ⟨⟨closedₛ[cq] q⟩,fun p t a x ax xx pa tX => ?_⟩
  let v : Fin 4 → N.Domain := Fin.cases t (Fin.cases p (Fin.cases i₀ (fun _ => i₁)))
  let η : Env U 4 := ⟨fun i => [⟨x,xx⟩,⟨a,ax⟩,⟨ω,wx⟩,⟨d,dx⟩].get i,fun _ => ⟨x,xx⟩⟩
  simp only [schema_read]
  refine (holds v η
    (Fin.cases tX (Fin.cases pa (Fin.cases iw (Fin.cases id' (fun i => i.elim0)))))).trans ?_
  have test (u : U.Domain) : Formula.satisfies (η.push u) (pr_base_m body) ↔
      Eg_valid_at_d ω d u.val a x := by
    apply (pr_base_sat_l I k dst tx _ body (eg_valid_at_delta_l ..)).trans
    exact eg_valid_at_sat_l k ..
  simp only [Formula.satisfies_exists_iff,test]
  constructor
  · rintro ⟨u,ou,n,nw,inj,ar⟩
    exact ⟨n,nw,eg_support_mono_l k inj (lim.1.transitive u.val ((ht _).mpr ⟨u.property,ou⟩)),ar⟩
  · rintro ⟨n,nw,inj,ar⟩
    obtain_dep ⟨u,ub,small⟩ := eg_support_bound_l Z hw lim nw inj
    exact ⟨⟨u,((ht u).mp ub).1⟩,lim.1.mem ub,n,nw,small,ar⟩

end YesMetaZFC.SetTheory.LargeCardinal
