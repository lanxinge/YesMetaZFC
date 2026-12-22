import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableAssignment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFilter
import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 同时实现可数多个导出测度一条件

把一个集合编码的条件族排成两列，支撑和低测试集分别成表。
只反射这两列，条件族的源码及其参数均可在壳外。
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

set_predicate Ew_condition_d / ew_condition_m (d ζ R x a E) in M :=
  ⟪∃ n, Fn0_d(n,ζ,a) ∧ ∀ e, Fn0_d(ζ,d,e) → ∀ t, Cp0_d(n,ζ,d,a,e,t) →
    t ∈ E → rd_entry0_sat_l(x,e,R)⟫

variable (hw : M.IsOmega ω) (dc : Dc_d I ω) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (sub : M.MemberSubset π σ) (fn : M.IsSetFunctionFromTo I σ V W)
    (fl : Fn0_d ω X L) (yes : ∀ x, M.mem x X → Ew_big_d ω d ζ F (fun e => Rd_entry_d x e R))
include hw dc seq fam sub fn fl yes

theoremₛ ew_rows_l :
    ∃ A B, Fn0_d ω S A ∧ Fn0_d ω V B ∧
      ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B →
        Eg_test_d σ a E ∧ ∃ x, Rd_entry_d i x L ∧ Ew_condition_d d ζ R x a E := by
  have total i (iw : M.mem i ω) : ∃ a, M.mem a S ∧ ∃ E, M.mem E V ∧
      Eg_test_d σ a E ∧ ∃ x, Rd_entry_d i x L ∧ Ew_condition_d d ζ R x a E := by
    obtain_dep ⟨x,xx,ix⟩ := fl.2.1 i iw
    obtain_dep ⟨n,a,U,E,nw,inj,au,eu,hit⟩ := yes x xx
    obtain_dep ⟨_,_,_,_,_,read⟩ := (fam.2.2 a U).mp au
    obtain_dep ⟨_,T,et,at'⟩ := (read E).mp eu
    have es : Rd_entry_d E T σ := by
      obtain_dep ⟨v,tag,in'⟩ := et
      exact ⟨v,tag,sub _ in'⟩
    exact ⟨a,(seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,E,fn.input_mem_of_pairMember es,
      ⟨T,es,at'⟩,x,ix,n,inj.1,hit⟩
  obtainₛ D,ds := ⟪ω ∪ S⟫
  obtainₛ P,rel₀,first := ⟪i,a ∈ D | ∃ E ∈ V, Eg_test_d(σ,a,E) ∧ ∃ x, rd_entry0_sat_l(i,x,L) ∧ Ew_condition_d(d,ζ,R,x,a,E)⟫ using I
  obtain_dep ⟨A,fa,chosen⟩ := dc_uniformize_l Z hw dc (X := S) (R := P) (by
    intro i iw
    obtain_dep ⟨a,as',yes⟩ := total i iw
    exact ⟨a,as',(first i a).mpr ⟨(ds i).mpr (.inl iw),(ds a).mpr (.inr as'),yes⟩⟩)
  obtainₛ T,tv := ⟪ω ∪ V⟫
  obtainₛ Q,rel₁,second := ⟪i,E ∈ T | ∃ a, rd_entry0_sat_l(i,a,A) ∧ Eg_test_d(σ,a,E) ∧
    ∃ x, rd_entry0_sat_l(i,x,L) ∧ Ew_condition_d(d,ζ,R,x,a,E)⟫ using I
  obtain_dep ⟨B,fb,pick⟩ := dc_uniformize_l Z hw dc (X := V) (R := Q) (by
    intro i iw
    obtain_dep ⟨a,_,ia⟩ := fa.2.1 i iw
    obtain_dep ⟨_,_,E,ev,yes⟩ := (first i a).mp (chosen i a ia)
    exact ⟨E,ev,(second i E).mpr ⟨(tv i).mpr (.inl iw),(tv E).mpr (.inr ev),a,ia,yes⟩⟩)
  refine ⟨A,B,fa,fb,?_⟩
  intro i a E ia ie
  obtain_dep ⟨_,_,b,ib,yes⟩ := (second i E).mp (pick i E ie)
  exact (fn0_function_l k fa).1.2 i b a ib ia ▸ yes

end YesMetaZFC.SetTheory.LargeCardinal
