import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLos
open scoped YesMetaZFC.Tactic.Slim

/-! # 常值名字与对角图

常值函数只用零元支撑。用坍塌的核判据把所有常值名字的像
汇成一张函数图，任取其代表都给出同一输出。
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
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

set_predicate Ew_const_d / ew_const_m (d ζ p x) in M using (Extensional M) :=
  ⟪∀ e, Fn0_d(ζ,d,e) → Ew_value_d(d,ζ,p,e,x)⟫

def Ew_diag_d (d ζ J j : M.Domain) : Prop :=
  ∀ {x y}, Rd_entry_d x y j → ∃ p, Rd_entry_d p y J ∧ Ew_const_d d ζ p x

include Z in
theoremₛ Eg_source_d.constant_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (ζ : M.Domain) (xx : M.mem x X) : ∃ p, Eg_word_d ω X d ζ X p ∧ Ew_const_d d ζ p x := by
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  have empty : Fn0_d z ζ z :=
    ⟨fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim,fun _ h => (zero _ h).elim⟩
  haveₛ⟨D,_,sp⟩ := src.space z zw
  haveₛ⟨E,ex,one⟩ := src.closed.exists_l k .pair xx xx xx
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (_ x z) ⟪x = z⟫
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => X⟩
  have read y t : φ.toBinarySchema.denote ρ y t ↔ y = x :=
    readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  haveₛ⟨f,fx,fn,at'⟩ := src.uniform_l Z zw sp ex φ ρ (fun _ => xx)
    fun t _ => ⟨x,(one x).mpr (.inl rfl),(read _ t).mpr rfl⟩
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k z z f
  refine ⟨p,⟨z,z,f,tag,zw,⟨empty,fun i h => (zero i h).elim⟩,fx,D,sp,
    fn.mono_target_l (src.transitive _ ex)⟩,fun e fe => ?_⟩
  haveₛ⟨t,comp⟩ := cp0_exists_l k empty fe
  haveₛ⟨y,_,ty⟩ := fn.2.1 t ((sp t).mpr comp.1)
  exact (Ew_value_d.read_l tag).mpr ⟨t,comp,(read _ _).mp (at' t y ty) ▸ ty⟩

/-- 任何包含内部函数的代表类都可用同一批常值名字。
唯一定值只用该代表类已经能区分不同的集合。 -/
theoremₛ Ew_raw_d.diagonal_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (sub : M.MemberSubset X P) (base : Ew_source_d k ω d ζ H F)
    (sep : Ew_separates_d ω d ζ P X F)
    (raw : Ew_raw_d ω d ζ P X F G R) (col : Wc_map_d G R Y J) :
    ∃ j, M.IsSetInjectionFromTo I j X Y ∧ Ew_diag_d d ζ J j := by
  have node {p y} (py : Rd_entry_d p y J) := (raw.node p).mp (col.function.bound_l py).1
  obtainₛ j,fn,read := ⟪x ∈ X ↦ y ∈ Y | ∃ p ∈ G,
    rd_entry0_sat_l(p,y,J) ∧ Ew_const_d(d,ζ,p,x)⟫ using I
  case total =>
    intro x xx
    haveₛ⟨p,⟨n,a,f,tag,nw,key,fx,ff⟩,cp⟩ := src.constant_l Z hw ζ xx
    have pg := (raw.node p).mpr ⟨n,a,f,tag,nw,key,sub _ fx,ff⟩
    haveₛ⟨y,_,py⟩ := col.function.2.1 p pg
    balance via []
  case bound =>
    rintro x y _ ⟨p,_,py,_⟩
    chaseₛ [col]
  case unique =>
    rintro x _ y z ⟨p,_,py,cp⟩ ⟨q,_,qz,cq⟩
    apply (raw.equal_l Z hw base sep col py qz).mpr
    apply (ew_cmp_iff_l true).mpr
    exact base.all_l Z hw fun e fe _ _ a b =>
      ((node py).unique_l k fe a (cp e fe)).trans ((node qz).unique_l k fe (cq e fe) b)
  have diag : Ew_diag_d d ζ J j := by
    intro x y xy
    haveₛ⟨_,p,_,py,cp⟩ := (read x y).mp xy
    exact ⟨p,py,cp⟩
  refine ⟨j,⟨fn,?_⟩,diag⟩
  intro x y z xz yz
  haveₛ⟨p,pz,cp⟩ := diag xz
  haveₛ⟨q,qz,cq⟩ := diag yz
  haveₛ⟨e,fe,eq⟩ := ((ew_cmp_iff_l true).mp ((raw.equal_l Z hw base sep col pz qz).mp rfl)).point_l Z base
  balance [eq, cp, cq]

end YesMetaZFC.SetTheory.LargeCardinal
