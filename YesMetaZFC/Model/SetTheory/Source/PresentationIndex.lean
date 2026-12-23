import YesMetaZFC.Model.SetTheory.Source.Presentation

/-! # 由小呈示在源内给像的任意集合子域编号

每个值选择原像的一个编号。不同原像可以表示同一值，
因此只用原图的单值性和原编号的单射性。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω c X R D B A μ p e : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Sc_name_index_d / sc_name_index_m (D e p x i) in M :=
  ⟪∃ y ∈ D, rd_entry0_sat_l(y,x,e) ∧ rd_entry0_sat_l(y,i,p)⟫

theoremₛ Sc_index_d.quotient_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (code : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (dx : M.mem D X) (mx : M.mem μ X) (px : M.mem p X) (num : Sc_index_d μ D p)
    (ex : M.mem e X) (eval : Fn0_d D B e) (ax : M.mem A X)
    (cover : ∀ x, M.mem x A → ∃ y, Rd_entry_d y x e) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo I f A μ := by
  let φ : BinarySchema 3 := {
    code := closedₛ set! (i x D e p) ⟪⌜sc_name_index_m⌝ₚ(D,e,p,x,i)⟫ }
  let ρ := envₛ[D,e,p]
  have sat x i : φ.denote ρ x i ↔ Sc_name_index_d D e p x i := readₛ sc_name_index_sat_l Z.1 ..
  have total x (xa : M.mem x A) : ∃ i, M.mem i μ ∧ φ.denote ρ x i := by
    haveₛ⟨y,yx⟩ := cover x xa
    have yd := (eval.bound_l yx).1
    haveₛ⟨i,im,yi⟩ := num.total _ yd
    exact ⟨i,im,(sat _ _).mpr ⟨y,yd,yx,yi⟩⟩
  haveₛ⟨f,fx,fn,read⟩ := sc_uniform_source_l Z hw tx code theory φ (by
    simp only [schema_read,φ,sc_name_index_m]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) ρ
    (by rowₛ) ax mx total
  refine ⟨f,fx,fn0_function_l k fn,?_⟩
  intro x z i xi zi
  haveₛ⟨u,ud,ux,ui⟩ := (sat _ _).mp (read _ _ xi)
  haveₛ⟨v,vd,vz,vi⟩ := (sat _ _).mp (read _ _ zi)
  obtain rfl := num.injective _ ud _ vd _ (fn.bound_l xi).2 ui vi
  exact (fn0_function_l k eval).1.2 _ _ _ ux vz

end YesMetaZFC.SetTheory.Internal
