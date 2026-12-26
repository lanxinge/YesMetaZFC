import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTableValues
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftDiagonal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.TableNames

/-! # 同一移位映射上的两份理论代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S d d' γ γ' f f' g P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w β m E E' B L s : M.Domain}
variable {T W G N V' H' b' ρ σ A₀ B₀ π θ L' G' p' q' K r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift
variable (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (top : Ru_top_d k ω c X θ d n E ρ g)
    (ob : M.IsOrdinal β) (outrow : Rth_level_d k ω e Y β n E' σ)
    (lift : Rth_lift_d π E ρ E' σ)
include tag tag' top ob outrow lift

/-- 让理论名字沿已经选定的名字图移动。两边先共用一个支撑，再从一个源内
截面函数同时得到原表的名字和目标表的名字。 -/
theoremₛ Ej_motion_d.tables_l (ne : ∃ x, M.mem x d) (inj : Co_inj0_d L L' s)
    (raw : Ew_raw_d ω d L P X F G V) (out : Ew_raw_d ω δ L' P' Y F' G' V')
    (motion : Ej_motion_d shift L L' s G G' N)
    (gr : M.mem γ ρ) (gg : Rd_entry_d γ γ' π) (pp : Rd_entry_d p p' N) (qq : Rd_entry_d q q' N) :
    ∃ r r', Rd_entry_d r r' N ∧ Ej_table_d d L E γ p q r ∧ Ej_table_d δ L' E' γ' p' q' r' := by
  have hw := shift.src.omega
  haveₛ⟨pg,pg'⟩ := motion.1.bound_l pp
  haveₛ⟨qg,qg'⟩ := motion.1.bound_l qq
  have np := (raw.node _).mp pg
  have nq := (raw.node _).mp qg
  let ps : Fin 2 → M.Domain := Fin.cases p fun _ => q
  have nodes : ∀ i, Eg_word_d ω P d L X (ps i) := by rowₛ
  haveₛ⟨_,_,_,_,mw,key,_⟩ := id np
  haveₛ⟨m,a,D,mw,ha,_,dh,sp,cov,u,rep⟩ := shift.src.common_l Z nodes mw key
  haveₛ⟨b,ab⟩ := cp0_exists_l k ha.1 inj.1
  haveₛ⟨Φ,first,eval⟩ := (motion.2 pp).refine_l Z shift ne inj.1 np mw ha (cov 0) (rep 0) ab
  haveₛ⟨Ψ,second,eval'⟩ := (motion.2 qq).refine_l Z shift ne inj.1 nq mw ha (cov 1) (rep 1) ab
  haveₛ⟨A₀,_,_,_,_,_,_,_,cut⟩ := shift.src.levels
  haveₛ⟨B₀,_,_,_,_,_,_,_,cut'⟩ := shift.dst.levels
  have lx : Ra_level_d A₀ X := ⟨_,cut.ordinal,cut.level⟩
  have ly : Ra_level_d B₀ Y := ⟨_,cut'.ordinal,cut'.level⟩
  haveₛ⟨low,_⟩ := tag.row_l Z hw lx shift.src.ready top.layer.theory
  haveₛ⟨sub,row⟩ := tag'.row_l Z hw ly shift.dst.ready outrow
  haveₛ⟨_,_,W,lb,lv,ht,vx,small⟩ := top.initial_l Z hw
  have wx := vx _ ((ht _).mp top.layer.wide).1
  have ot := (top.height.nonempty_limit_l Z cut.ordinal cut.level wx).1
  haveₛ⟨T,tw,sq⟩ := small.space _ mw
  have dv : M.mem D W := Z.1.eq_of_same_members T D (fun t => (sq t).trans (sp t).symm) ▸ tw
  have fn := shift.lang.map.inject.1
  haveₛ⟨D',_,dd⟩ := fn.2.2 _ (vx _ dv)
  haveₛ⟨f,f',ff,fd,_,tab,tab'⟩ := lift.parallel_l Z shift.lang hw lx ly shift.src.amenable shift.dst.amenable
    low sub top.prior row ot ob top.layer.theory outrow wx lb lv ht vx dv dd gr gg
    (Φ := fun t y => Rd_entry_d t y (u 0)) (Ψ := fun t y => Rd_entry_d t y (u 1))
    (Φ' := Φ) (Ψ' := Ψ) first second
  haveₛ⟨r,rt⟩ := pc_triple_exists_l k m a f
  have nr : Eg_word_d ω X d L X r := ⟨m,a,f,rt,mw,ha,fn.input_mem_of_pairMember ff,D,sp,fd⟩
  have rg := (raw.node r).mpr (nr.enlarge_l (shift.src.internal_l Z) (fun _ t => t))
  haveₛ⟨r',rg',rr⟩ := motion.1.2.1 _ rg
  haveₛ⟨_,_,_,b',v,z,rt₀,rt',ab',fv,read⟩ :=
    (motion.2 rr).internal_l Z shift inj nr ((out.node _).mp rg')
  obtain ⟨rfl,rfl,rfl⟩ := rt.unique_l rt₀
  obtain rfl := cp0_unique_l Z.1 ha.1 inj.1 ab ab'
  obtain rfl := fn.1.2 f f' v ff fv
  refine ⟨r,r',rr,ej_table_l k np nq ?_ ?_ tab rt (fun _ _ x => x),
    ej_table_l k ((out.node _).mp pg') ((out.node _).mp qg') eval eval' tab' rt'
      (fun t y h => ((read t y).mp h).2)⟩
  · exact fun w fw t ct y _ => ((rep 0).read_l Z np fw ct).symm
  exact fun w fw t ct y _ => ((rep 1).read_l Z nq fw ct).symm

end YesMetaZFC.SetTheory.LargeCardinal
