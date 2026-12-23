import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableMeasures

/-! # 恒等坐标代入给出各个有限幂的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R d P a r δ A n t h H D q μ E s K : M.Domain}

/-- 秩层包含字母表上所有混合长度的测试。 -/
set_predicate Ek_full_d / ek_full_m (ω d X) in M :=
  ⟪∀ A, (∀ t ∈ A, Eg_tuple_d(ω,d,t)) → A ∈ X⟫

theoremₛ Ek_full_d.test_l (full : Ek_full_d ω d X) (nw : M.mem n ω)
    (ar : Eg_arity_d d n A) : Ek_test_d ω d X A :=
  have low : ∀ t, M.mem t A → Eg_tuple_d ω d t := fun t h => ⟨n,nw,ar t h⟩
  ⟨full _ low,low⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ep_source_d.full_l (src : Ep_source_d I ω d K X R) (rank : V_d I δ X) :
    Ek_full_d ω d X := by
  intro A low
  apply v_subset_mem_l I rank src.finite.mem_l
  intro t ta
  haveₛ⟨n,nw,ft⟩ := low t ta
  exact (src.finite_l k _).mpr ⟨n,nw,fn0_function_l k ft⟩

include Z in
/-- 从全列空间拉回 n 元层。位置图取恒等图，因此也适用于 n = 0。 -/
theoremₛ Ek_reflect_d.power_l (hw : M.IsOmega ω) (full : Ek_full_d ω d X)
    (row : Ek_reflect_d ω A d μ X Y E) (nw : M.mem n ω)
    (sp : Ep_space_d d n D) (dh : Rd_entry_d D H E) : Ep_space_d μ n H := by
  haveₛ⟨_,_,table,typed,bool,subst,_⟩ := row
  haveₛ⟨K,space⟩ := ZF.fseq_space_exists_l I Z hw d
  have low t (tk : M.mem t K) : Eg_tuple_d ω d t := by
    haveₛ⟨r,rw,ft⟩ := (space _).mp tk
    exact ⟨r,rw,fn0_of_function_l k ft⟩
  have all t (h : Eg_tuple_d ω d t) : M.mem t K := by
    haveₛ⟨r,rw,ft⟩ := h
    exact (space t).mpr ⟨r,rw,fn0_function_l k ft⟩
  haveₛ⟨P,kp⟩ := table.total_l (X := K) ⟨full K low,low⟩
  obtainₛ q,id := ⟪idₛ(n)⟫ using I
  have fq := fn0_of_function_l k id.1.1
  have inv : Ek_preimage_d n n d q K D :=
    fun s t fs comp => iff_of_true ((sp _).mpr fs) (all t ⟨n,nw,comp.1⟩)
  intro a
  refine ⟨typed _ nw _ _ dh (fun _ h => (sp _).mp h) _,?_⟩
  intro fa
  haveₛ⟨t,cp⟩ := cp0_exists_l k fq fa
  exact (subst n nw n nw q K D P H fq kp dh inv a t fa cp).mpr
    (bool.1 _ _ kp all t ⟨n,nw,cp.1⟩)

end YesMetaZFC.SetTheory.LargeCardinal
