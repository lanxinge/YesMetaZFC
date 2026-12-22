import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpaceCertificate
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage
import YesMetaZFC.Model.SetTheory.Source.Rudimentary
import YesMetaZFC.Model.SetTheory.Source.UniformSchema

/-! # 有限支撑求值需要的源模型闭性

只在 d 的有限幂上选取见证，逐点候选值落在一个旧集合的一步 rud 扩张里。
Jensen 层先把它放进一个共同的传递界，再在界的一步扩张里选取。
实际超幂的源在这些小定义域上已有收集，取值界由统一化产生。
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

structure Eg_source_d (ω d X : M.Domain) : Prop where
  transitive : M.TransitiveSet X
  closed : Rd_closed_d X
  space : ∀ n, M.mem n ω → ∃ D, M.mem D X ∧ Ep_space_d d n D
  collect : ∀ {n D T V}, M.mem n ω → Ep_space_d d n D → M.mem T X → Rd_step_d T V →
    ∀ {p} (φ : Delta0BinarySchema p) (ρ : Env M p), (∀ i, M.mem (ρ.bound i) X) →
      (∀ x, M.mem x D → ∃ y, M.mem y V ∧ φ.toBinarySchema.denote ρ y x) →
      ∃ f B, M.mem f X ∧ M.mem B X ∧ Fn0_d D B f ∧
        ∀ x y, Rd_entry_d x y f → φ.toBinarySchema.denote ρ y x

include Z in
theoremₛ ja_generated_source_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (dx : M.mem d X) : Eg_source_d ω d X := by
  have cl := (ja_value_closed_l K oa lx).1
  refine ⟨ja_value_trans_l K lx,cl,?_,?_⟩
  · intro n nw
    obtain_dep ⟨D,Dx,sp⟩ := ja_finite_space_l Z hw oa lx dx nw
    exact ⟨D,Dx,fun s => (sp s).trans ⟨fn0_of_function_l k,fn0_function_l k⟩⟩
  · intro n D T V nw sp tx step p φ ρ par total
    obtain_dep ⟨E,ex,pow⟩ := ja_finite_space_l Z hw oa lx dx nw
    have Dx : M.mem D X := Z.1.eq_of_same_members E D (fun s =>
      (pow s).trans (Iff.trans ⟨fn0_of_function_l k,fn0_function_l k⟩ (sp s).symm)) ▸ ex
    obtain_dep ⟨U,ux,tr,tu⟩ := ja_transitive_enclosure_l Z lx tx
    obtain_dep ⟨W,sw⟩ := rd_step_exists_l k U
    have wx := rd_step_closed_l k cl ux tr sw
    have sub := rd_step_mono_l (tr T tu) step sw
    obtain_dep ⟨f,fx,fn,read⟩ := ja_uniform_l Z oa lx Dx wx φ ρ par
      (fun x h => (total x h).imp fun y hy => ⟨sub y hy.1,hy.2⟩)
    exact ⟨f,W,fx,wx,fn,read⟩

theoremₛ Ep_source_d.generated_source_l {K₀} (src : Ep_source_d I ω d K₀ X R) :
    Eg_source_d ω d X := by
  obtain_dep ⟨c,mx⟩ := src.code
  have tr := src.transitive
  have cl := src.theory.rud_l Z src.omega tr mx
  refine ⟨tr,cl,fun _ nw => src.space_l Z nw,?_⟩
  intro n D T V nw sp tx step p φ ρ par total
  have sub : M.MemberSubset V X := by
    intro y yv
    rcases (step y).mp yv with yt | ⟨o,a,b,u,at',bt,ut,op⟩
    · exact tr _ tx _ yt
    · exact cl o a b u (tr _ tx _ at') (tr _ tx _ bt) (tr _ tx _ ut) y op
  let ψ : Delta0BinarySchema p := {
    code := closedₛ binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)
    delta0 := deltaₛ φ.delta0.bind_l _ }
  have sat x y : ψ.toBinarySchema.denote ρ x y ↔ φ.toBinarySchema.denote ρ y x := by
    simp only [ψ,schema_read,binary_pred_sat_l]
    rfl
  have Dx := src.space_mem_l Z nw sp
  obtain_dep ⟨f,B,fx,bx,fn,read⟩ := (src.uniform_l Z nw sp).delta_l Z src.omega mx tr Dx Dx
    (fun _ h => h) ψ ρ par (fun x h =>
      (total x h).imp fun y hy => ⟨sub y hy.1,(sat x y).mpr hy.2⟩)
  exact ⟨f,B,fx,bx,fn,fun x y e => (sat x y).mp (read x y e)⟩

include Z in
/-- 若有现成的值域 E，用隶属守卫使选出的函数仍取值于 E。 -/
theoremₛ Eg_source_d.uniform_l (src : Eg_source_d ω d X) (nw : M.mem n ω)
    (sp : Ep_space_d d n D) (ex : M.mem E X) {p} (φ : Delta0BinarySchema p)
    (ρ : Env M p) (par : ∀ i, M.mem (ρ.bound i) X)
    (total : ∀ x, M.mem x D → ∃ y, M.mem y E ∧ φ.toBinarySchema.denote ρ y x) :
    ∃ f, M.mem f X ∧ Fn0_d D E f ∧ ∀ x y, Rd_entry_d x y f → φ.toBinarySchema.denote ρ y x := by
  let ψ : Delta0BinarySchema (p+1) := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 2))
      (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ) (.bound 1) .newest)
    delta0 := deltaₛ .conj (.mem ..) (φ.delta0.bind_l _) }
  have sat y x : ψ.toBinarySchema.denote (ρ.push E) y x ↔ M.mem y E ∧ φ.toBinarySchema.denote ρ y x := by
    simp only [ψ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,binary_pred_sat_l]
    rfl
  obtain_dep ⟨V,step⟩ := rd_step_exists_l k E
  obtain_dep ⟨f,_,fx,_,fn,read⟩ := src.collect nw sp ex step ψ (ρ.push E) (Fin.cases ex par)
    (fun x h => (total x h).imp fun y hy => ⟨(step y).mpr (.inl hy.1),(sat y x).mpr hy⟩)
  have law x y e := (sat y x).mp (read x y e)
  exact ⟨f,fx,fn.retarget_l (fun x y e => (law x y e).1),fun x y e => (law x y e).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
