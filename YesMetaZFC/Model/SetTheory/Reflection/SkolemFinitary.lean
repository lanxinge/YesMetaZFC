import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem

/-! # 在实际司寇伦图中登记指定有限元运算 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 恒真公式的任意见证都合法。把一条此类规则的选值指定为原运算，
    保留整个内部司寇伦规格，并使每个闭集同时对指定运算闭合。 -/
theorem Ssk_d.reserve_l {ω c X R u C S T D K f : M.Domain}
    (hw : M.IsOmega ω) (model : Smdl_d I c X R) (ssk : Ssk_d I ω c X u C S T D K)
    (ff : M.IsSetFunctionFromTo I f S X) :
    ∃ K' t, Ssk_d I ω c X u C S T D K' ∧ M.mem t T ∧
      ∀ s p x, (kp_pair_l (ZF.modelsKP Z)).Codes p t s → (M.PairMember I p x K' ↔ M.PairMember I s x f) := by
  classical
  obtain_dep ⟨a,n,F,k,_,code,_,comp⟩ := source_compile_l I Z hw
    (.imp .falsum .falsum : Formula 1 0) (by simp [Definitional.Formula.FreeClosed])
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨t,tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total a o
  have tT := (ssk.labels t).mpr ⟨a,(ssk.codes a).mpr ⟨n,F,k,code⟩,o,ow,tag⟩
  have valid {s x : M.Domain} (hs : M.mem s S) (hx : M.mem x X) : Ssk_wit_d I ω c X u a o s x := by
    obtain_dep ⟨l,hl,fs⟩ := (ssk.params s).mp hs
    obtain_dep ⟨b,fill,fb⟩ := senv_fill_exists_l I Z fs ssk.point
    obtain_dep ⟨g,update,fg⟩ := senv_update_exists_l I Z fb ow hx
    obtain_dep ⟨E,space,_⟩ := senv_space_l I Z ω model.2.1
    let ρ : Env (smdl_structure_l I (R := R) model.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨u,ssk.point⟩⟩
    exact_pack ⟨l,b,g,hl,fs,fill,update,
      (satisfies_decode_l I Z.1 model code space).mpr
        ((comp X R model.2.1 E space g ((space g).mpr fg) ρ (fun i => Fin.elim0 i)).mpr
          (by exact fun h => h))⟩
  let ρ : Env M 3 := ⟨Fin.cases t (Fin.cases f (fun _ => K)),fun _ => K⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ .disj
      (.existsE (.conj (kpair0_m (.bound 2) (.bound 3) .newest) (rd_entry0_m .newest (.bound 1) (.bound 4))))
      (.conj (.neg (.existsE (kpair0_m (.bound 2) (.bound 3) .newest)))
        (rd_entry0_m (.bound 1) .newest (.bound 4))) }
  have sat p x : ψ.denote ρ p x ↔ (∃ s, KPair_d M p t s ∧ Rd_entry_d s x f) ∨
      ((¬ ∃ s, KPair_d M p t s) ∧ Rd_entry_d p x K) := by
    simp only [ψ,schema_eval,Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
      Formula.satisfies_exists_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨K',fn,read⟩ := ZFC.uniformize_formula_l I CM ψ ρ (X := D) (Y := X) (by
    intro p hp
    obtain_dep ⟨t',_,s,hs,pair⟩ := (ssk.domain p).mp hp
    by_cases et : t' = t
    · subst t'
      obtain_dep ⟨x,hx,sx⟩ := ff.2.2 s hs
      exact ⟨x,hx,(sat p x).mpr (.inl ⟨s,pair,sx⟩)⟩
    · obtain_dep ⟨x,hx,px⟩ := ssk.graph.2.2 p hp
      exact ⟨x,hx,(sat p x).mpr (.inr ⟨fun ⟨s',ps'⟩ => et (((kp_pair_l (ZF.modelsKP Z)).injective pair ps').1),px⟩)⟩)
  refine ⟨K',t,⟨ssk.point,ssk.codes,ssk.params,ssk.labels,ssk.domain,fn,?_⟩,tT,?_⟩
  · intro p x px
    rcases (sat p x).mp (read p x px) with ⟨s,pair,_⟩ | ⟨_,edge⟩
    · obtain_dep ⟨t',_,s',hs,ps'⟩ := (ssk.domain p).mp (fn.input_mem_of_pairMember px)
      obtain ⟨_,rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective pair ps'
      exact_pack ⟨a,o,t,s,tag,pair,.inl (valid hs (fn.output_mem_of_pairMember px))⟩
    · exact ssk.select p x edge
  · intro s p x ps
    constructor
    · intro px
      rcases (sat p x).mp (read p x px) with ⟨s',ps',hx⟩ | ⟨no,_⟩
      · exact ((kp_pair_l (ZF.modelsKP Z)).injective ps' ps).2 ▸ hx
      · exact (no ⟨s,ps⟩).elim
    · intro sx
      obtain_dep ⟨y,_,py⟩ := fn.2.2 p ((ssk.domain p).mpr ⟨t,tT,s,ff.input_mem_of_pairMember sx,ps⟩)
      rcases (sat p y).mp (read p y py) with ⟨s',ps',hy⟩ | ⟨no,_⟩
      · exact ff.1.2 s y x (((kp_pair_l (ZF.modelsKP Z)).injective ps' ps).2 ▸ hy) sx ▸ py
      · exact (no ⟨s,ps⟩).elim

end YesMetaZFC.SetTheory.Internal
