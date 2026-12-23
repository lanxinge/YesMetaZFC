import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableSubstitution

/-! # 把含重复坐标的测试送到无重复支撑
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c R d i A V n t h q u B s K m : M.Domain}

/-- 把 n 个位置压到 m 个不同坐标上的逆像。K 是全部有限 d 列。 -/
set_predicate Ek_pull_d / ek_pull_m (m n d q A K B) in M :=
  ⟪∀ s ∈ K, s ∈ B ↔ Fn0_d(m,d,s) ∧ ∃ t ∈ A, Cp0_d(n,m,d,q,s,t)⟫

theoremₛ ek_pull_delta_l {l} (m n d q A K B : Term l) : (ek_pull_m m n d q A K B).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.conj (fn0_delta_l ..) (.existsMem _ (cp0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (src : Ep_source_d I ω d K V R)
include src

theoremₛ Ep_source_d.pullback_l (mw : M.mem m ω) (nw : M.mem n ω)
    (fn : Fn0_d n m q) (av : M.mem A V) :
    M.mem q K ∧ ∃ B, Ek_test_d ω d V B ∧ Ek_pull_d m n d q A K B := by
  haveₛ⟨c,mv⟩ := src.code
  have space := src.finite_l k
  have low : M.MemberSubset m d := fun i im => src.below i (src.omega.transitive k _ mw _ im)
  have qk := (space q).mpr ⟨n,nw,fn0_function_l k (fn.mono_target_l low)⟩
  let φ : UnarySchema 5 := {code := closedₛ set! (s m n d q A)
    ⟪⌜fn0_m⌝ₚ(m,d,s) ∧ ∃ t ∈ A, ⌜cp0_m⌝ₚ(n,m,d,q,s,t)⟫}
  haveₛ⟨B,bv,bs⟩ := sc_separate_source_l I Z src.omega src.transitive mv src.theory φ
    (by simp only [φ,schema_read]; exact .conj (fn0_delta_l ..) (.existsMem _ (cp0_delta_l ..)))
    envₛ[m,n,d,q,A] (by rowₛ [src.transitive _ src.omega_mem _ mw,src.transitive _ src.omega_mem _ nw,
      src.cardinal_mem,src.transitive _ src.finite.mem_l _ qk,av]) src.finite.mem_l
  refine ⟨qk,B,(Ek_test_d.word_l k space).mpr ⟨bv,fun _ h => ((bs _).mp h).1⟩,?_⟩
  intro s sk
  refine (bs s).trans ((and_iff_right sk).trans ?_)
  simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_existsMem_iff,
    fn0_sat_l Z.1,cp0_sat_l Z.1]
  rfl

theoremₛ Ek_pull_d.read_l (mw : M.mem m ω) (fn : Fn0_d n m q)
    (test : Ek_test_d ω d V B) (pull : Ek_pull_d m n d q A K B) :
    Eg_arity_d d m B ∧ Ek_preimage_d n m d q A B := by
  have sp := src.finite_l k
  have bk := ((Ek_test_d.word_l k sp).mp test).2
  refine ⟨fun t tb => ((pull t (bk _ tb)).mp tb).1,?_⟩
  intro s t fs cp
  rw [pull s ((sp _).mpr ⟨m,mw,fn0_function_l k fs⟩),and_iff_right fs]
  exact ⟨fun ⟨u,ua,cs⟩ => cp0_unique_l Z.1 fn fs cs cp ▸ ua,fun h => ⟨t,h,cp⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
