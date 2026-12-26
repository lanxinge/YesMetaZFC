import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformChoice

/-! # 单表查询的全部成功对在投射层上可截取 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i x a A V t h H D p u α β E B : M.Domain}
variable {J L Q U W σ θ K C v q n w η : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
section
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {kind : Ru_kind M} {Φ Ψ : M.Domain → M.Domain → Prop}
    (prior : Rk_prev_d k ω c X θ D kind)
    (name : Ru_def_d hs kind (n := 2) (fun v => Φ (v 0) (v 1)))
    (matrix : Rs_def_d hs (n := 2) (fun v => Ψ (v 0) (v 1)))
include prior name matrix
variable (ht : Ra_height_d θ X) (layer : Rg_level_d k ω c X θ n D σ)
    (lb : M.IsLimitOrdinal β) (lu : Ja_value_d C β U) (hu : Ra_height_d σ U)
    (ux : M.MemberSubset U X)
    (old : ∀ E, M.mem E U → ∀ W, M.mem W X → M.MemberSubset W E → M.mem W U)
include ht layer lb lu hu ux old

/-- 只需在一个传递低域上核验查询。记录表取恒等函数为输入，
名字坐标的窗口同时覆盖同一低域，从而一次收回整个截面。 -/
theoremₛ Rk_register_d.closed_l (reg : Rk_register_d X D σ U Φ Ψ H) : Ra_closed_d H U := by
  refine ⟨(ja_value_closed_l K lb.1 lu).1,?_⟩
  intro E eu W cut
  haveₛ⟨J,ju,tj,ej⟩ := ja_transitive_enclosure_l Z lu eu
  have jx := ux _ ju
  haveₛ⟨f,fx,inj,fixed⟩ := ja_inclusion_l Z oa lx jx jx (fun _ h => h)
  have graph := prior.ready.internal_l Z hw oa lx hs cl fx
  have fn := fn0_of_function_l k (inj.1.mono_target_l I (ja_value_trans_l K lx _ jx))
  haveₛ⟨V,_,L,_,tv,_,jv,_,le,rows⟩ := prior.records_l Z hw oa lx hs cl ht layer name matrix
    lb lu hu ux ju graph fn ju
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (p J L) ⟪∃ x ∈ J, ∃ a ∈ J, ⌜kpair0_m⌝ₚ(p,x,a) ∧ ⌜rd_entry0_m⌝ₚ(x,a,L)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let η := envₛ[J,L]
  have sat p : φ.toUnarySchema.denote η p ↔
      ∃ x, M.mem x J ∧ ∃ a, M.mem a J ∧ KPair_d M p x a ∧ Rd_entry_d x a L := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨Q,qx,sep⟩ := ja_separation_l Z oa lx (ux _ eu) φ η (by rowₛ)
  have tu := ja_value_trans_l K lu
  have eq : W = Q := by
    refine Z.1.eq_of_same_members W Q fun p => (ra_cut_iff_l.mp cut p).trans
      ((and_congr_right fun pe => (reg p).trans (Iff.trans ?_ (sat p).symm)).trans (sep p).symm)
    constructor
    · rintro ⟨_,x,_,a,_,tag,yes⟩
      haveₛ⟨xj,aj⟩ := tag.mem_l M tj (tj _ ej _ pe)
      exact ⟨x,xj,a,aj,tag,(rows _ _ (fixed x xj) a).mpr ⟨tv _ jv _ aj,yes⟩⟩
    rintro ⟨x,xj,a,aj,tag,hit⟩
    exact ⟨tu _ eu _ pe,x,tu _ ju _ xj,a,tu _ ju _ aj,tag,((rows _ _ (fixed _ xj) _).mp hit).2⟩
  exact old E eu W (eq.symm ▸ qx) (fun _ h => (cut.1 _ h).1)

end

variable {Φ Ψ : M.Domain → M.Domain → Prop}

include Z in
/-- 一次成功只用到一个名字。不要求其他合法的输入可命名。 -/
theoremₛ Rk_register_d.put_l {w : M.Domain} (hu : Ra_height_d σ U) (ux : M.MemberSubset U X)
    (cx : Rd_closed_d X) (cu : Rd_closed_d U) (reg : Rk_register_d X D σ U Φ Ψ H)
    (xu : M.mem x U) (input : Rg_input_d X D σ w) (hit : Ψ w x)
    (named : ∃ u, M.mem u U ∧ ∀ v, M.mem v X → (Φ u v ↔ v = w)) :
    ∃ a, M.mem a U ∧ Rd_entry_d x a H := by
  haveₛ⟨u,uu,only⟩ := named
  haveₛ⟨i,is',q,qx,t,tx,row,tag⟩ := id input
  have iu := ((hu _).mp is').1
  haveₛ⟨a,au,key⟩ := cu.pair_l k iu uu
  haveₛ⟨p,pu,pair⟩ := cu.pair_l k xu au
  have wx := input.mem_l Z cx (fun _ h => ux _ ((hu _).mp h).1)
  exact ⟨a,au,p,pair,(reg _).mpr ⟨pu,x,xu,a,au,pair,w,wx,hit,i,is',u,ux _ uu,key,
    (only w wx).mpr rfl,fun v vx => (only v vx).mp,q,qx,t,tx,row,tag⟩⟩

theoremₛ Rk_register_d.get_l (reg : Rk_register_d X D σ U Φ Ψ H) (hit : ∃ a, M.mem a U ∧ Rd_entry_d x a H) :
    ∃ w, Rg_input_d X D σ w ∧ Ψ w x := by
  obtain ⟨a,_,p,pair,ph⟩ := hit
  haveₛ⟨_,_,_,_,_,key,w,ok⟩ := (reg _).mp ph
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
  exact ⟨w,ok.input_l,ok.2.1⟩

include Z in
theoremₛ Rk_register_d.projection_l (hu : Ra_height_d σ U) (ux : M.MemberSubset U X)
    (cx : Rd_closed_d X) (cu : Rd_closed_d U)
    (cover : Rk_cover_d X D σ U Φ) (reg : Rk_register_d X D σ U Φ Ψ H) (xu : M.mem x U) :
    (∃ w, Rg_input_d X D σ w ∧ Ψ w x) ↔ ∃ a, M.mem a U ∧ Rd_entry_d x a H := by
  refine ⟨?_,reg.get_l⟩
  rintro ⟨w,input,yes⟩
  exact reg.put_l Z hu ux cx cu xu input yes (cover w input)

end YesMetaZFC.SetTheory.InnerModel
