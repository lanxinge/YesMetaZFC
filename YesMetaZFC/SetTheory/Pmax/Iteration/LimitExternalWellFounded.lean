import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.OrdinalChoice

/-! # 非可数共尾极限的外部良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
private set_predicate Il_desc_stage_d / il_desc_stage_m (G f δ i k) in M using hE :=
  ⟪∃ y p x, rd_entry0_sat_l(i,y,f) ∧ It_map_d(G,k,δ,p) ∧ rd_entry0_sat_l(x,y,p)⟫

section
variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 极限行已有的下降列在一个共同较早行中产生同一串下降边。
    取每个值出现的最小阶段。ZF 收集实际序数值函数，再用内部共尾度界住其值域。 -/
theorem il_limit_descent_pull_l {ω α T Q G δ μ b Y S f : M.Domain} (hw : M.IsOmega ω)
    (cof : M.IsCofinality I μ δ) (wμ : M.mem ω μ)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T)
    (limits : Il_input_limits_d Z α Q G) (db : Rd_entry_d δ b Q) (dst : Smdl_d I b Y S)
    (down : Il_descent_d ω Y S f) :
    ∃ k c X R p g, M.mem k δ ∧ Rd_entry_d k c Q ∧ Smdl_d I c X R ∧ It_map_d G k δ p ∧
      Il_descent_d ω X R g ∧ ∀ i x, Rd_entry_d i x g ↔ M.mem i ω ∧ ∃ y, Rd_entry_d i y f ∧ Rd_entry_d x y p := by
  have δα := (diag.model_domain δ).mpr ⟨b,db⟩
  obtain_dep ⟨_,sequence⟩ := cof.hasCofinalSequence
  have lim : M.IsLimitOrdinal δ := sequence.isLimitOrdinal
  let ρ : Env M 3 := ⟨Fin.cases G (Fin.cases f (fun _ => δ)),fun _ => δ⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 4)) (il_desc_stage_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest) }
  have sat i k : φ.denote ρ i k ↔ M.mem k δ ∧ Il_desc_stage_d G f δ i k := by
    apply (BinarySchema.read_open _ _ ρ i k).trans
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, il_desc_stage_sat_l Z.1]
    rfl
  obtain_dep ⟨F,fn₀,read⟩ := ZF.ordinal_uniformize_l Z φ ρ (D := ω) lim.1
    (fun i iw => by
      obtain_dep ⟨y,yY,iy⟩ := down.1.2.1 i iw
      obtain_dep ⟨k,kδ,p,x,leg,xy⟩ := limits δ b Y S δα lim db dst y yY
      exact ⟨k,(sat i k).mpr ⟨kδ,y,p,x,iy,leg,xy⟩⟩)
    (fun i k _ h => ((sat i k).mp h).1)
  have fn := fn0_function_l kp fn₀
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨k,kδ,bound⟩ := (cof.range_bounded_of_domain_mem Z I wμ fn ran).exists_bound
  have kα := diag.order.ordinal.transitive δ δα k kδ
  obtain_dep ⟨c,X,R,kc,src⟩ := diag.model_l Z kα
  obtain ⟨p,kp₀⟩ := diag.map_l Z (linear k δ δα kδ)
  have mp := diag.elementary k δ p c X R b Y S kp₀ kc db src dst
  let η : Env M 2 := ⟨Fin.cases f (fun _ => p),fun _ => δ⟩
  let ψ : BinarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have spec i x : ψ.denote η i x ↔ ∃ y, Rd_entry_d i y f ∧ Rd_entry_d x y p := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,gg,vals⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := ω) (target := X)
    (fun i iw => by
      obtain_dep ⟨j,jδ,ij⟩ := fn.2.2 i iw
      have jα := diag.order.ordinal.transitive δ δα j jδ
      have jk := (bound j ((ran j).mpr ⟨i,ij⟩)).elim (fun e => e.symm ▸ diag.order.refl k kα) (linear j k kα)
      obtain_dep ⟨y,p₀,x,iy,jp,xy⟩ := ((sat i j).mp (read i j ij)).2
      obtain_dep ⟨a,A,U,ja,pre⟩ := diag.model_l Z jα
      obtain_dep ⟨l,jl⟩ := diag.map_l Z jk
      have old := diag.elementary j δ p₀ a A U b Y S jp ja db pre dst
      have move := diag.elementary j k l a A U c X R jl ja kc pre src
      obtain_dep ⟨x',_,xx⟩ := move.1.1.2.2 x (old.1.1.input_mem_of_pairMember xy)
      have x'y : Rd_entry_d x' y p := by
        obtain_dep ⟨y',_,x'y'⟩ := mp.1.1.2.2 x' (move.1.1.output_mem_of_pairMember xx)
        have e := old.1.1.1.2 x y' y (diag.comp j k δ l p p₀ jl kp₀ jp x x' y' xx x'y') xy
        exact e ▸ x'y'
      exact ⟨x',(spec i x').mpr ⟨y,iy,x'y⟩⟩)
    (fun i _ x x' hx hx' => by
      obtain_dep ⟨y,iy,xy⟩ := (spec i x).mp hx
      obtain_dep ⟨y',iy',xy'⟩ := (spec i x').mp hx'
      have e := (fn0_function_l kp down.1).1.2 i y y' iy iy'
      exact mp.1.2 x x' y xy (e.symm ▸ xy'))
    (fun i x _ h => ((spec i x).mp h).elim fun _ read => mp.1.1.input_mem_of_pairMember read.2)
  have exactVals i x : Rd_entry_d i x g ↔ M.mem i ω ∧ ∃ y, Rd_entry_d i y f ∧ Rd_entry_d x y p :=
    (vals i x).trans (and_congr_right fun _ => spec i x)
  refine_pack ⟨k,c,X,R,p,g,kδ,kc,src,kp₀,⟨fn0_of_function_l kp gg,?_⟩,exactVals⟩
  intro i iw j jw ij x _ y _ ix jy
  obtain_dep ⟨_,a,ia,xa⟩ := (exactVals i x).mp ix
  obtain_dep ⟨_,b,jb,yb⟩ := (exactVals j y).mp jy
  exact (mp.relation_l I Z hw src dst yb xa).mpr
    (down.2 i iw j jw ij a (down.1.bound_l ia).2 b (down.1.bound_l jb).2 ia jb)

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 共尾度大于 ω 时，良基的各较早行保证整个极限行良基。 -/
theorem il_limit_diagram_wf_l {ω α T Q G δ μ b Y S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (cof : M.IsCofinality I μ δ) (wμ : M.mem ω μ)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T)
    (limits : Il_input_limits_d Z α Q G) (db : Rd_entry_d δ b Q) (dst : Smdl_d I b Y S)
    (earlier : ∀ k c X R, M.mem k δ → Rd_entry_d k c Q → ∀ src : Smdl_d I c X R,
      WellFounded (smdl_structure_l I (R := R) src.2.1).mem) :
    WellFounded (smdl_structure_l I (R := S) dst.2.1).mem := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨f,down⟩ := il_external_relation_descent_l Z hw (ZFC.dc_l I CM hw) wf bad
  obtain_dep ⟨k,c,X,R,p,g,kδ,kc,src,_,desc,_⟩ := il_limit_descent_pull_l Z hw cof wμ diag linear limits db dst down
  exact il_descent_not_wf_l Z hw src desc (earlier k c X R kδ kc src)

end YesMetaZFC.SetTheory.Pmax
