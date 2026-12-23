import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableUltrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePullback

/-! # 从表构造的超幂逐项还原原表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P a b A n t h H D F q μ E B J : M.Domain}
variable {Q U W N U' K m : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在无重复支撑上用同一测度判读原表和超幂图。
对一般列先抽取无重复支撑，再在两边应用同一位置图。 -/
theoremₛ Ek_lift_d.recover_l (lift : Ek_lift_d k ω d μ X E N j)
    (row : Ek_reflect_d ω A d μ X X E) (space : Fseq_space_d I ω μ S) :
    Ex_derived_d j S E := by
  haveₛ⟨F,K,R,c,b,Q,src,_,_,_,edge,fam,_,_⟩ := lift.data
  haveₛ⟨l,crit,low⟩ := edge.critical
  haveₛ⟨_,_,table,_,_,subst,_⟩ := row
  intro B Y by'
  have bv := (table.read_l by').1.1
  haveₛ⟨P,_,bp⟩ := edge.map.inject.1.2.2 _ bv
  refine ⟨P,bp,fun t => ?_⟩
  have ts : M.mem t Y → M.mem t S :=
    ((Ek_test_d.word_l k space).mp (table.read_l by').2).2 t
  by_cases inS : M.mem t S
  case neg => exact iff_of_false (fun ty => inS (ts ty)) (fun h => inS h.1)
  rw [and_iff_right inS]
  haveₛ⟨n,nw,ft⟩ := (space t).mp inS
  have fn := fn0_of_function_l k ft
  haveₛ⟨m,a,mw,inj,sub,_⟩ := eg_joint_l Z src.omega nw nw fn fn
  haveₛ⟨q,fq,cp⟩ := sub.map_l Z fn inj
  haveₛ⟨_,D,test,pull⟩ := src.pullback_l Z mw nw fq bv
  haveₛ⟨ar,inv⟩ := pull.read_l Z src mw fq test
  haveₛ⟨H,dh⟩ := table.total_l test
  haveₛ⟨U,au⟩ := fam.total m a mw inj.1
  haveₛ⟨J,_,dj⟩ := edge.map.inject.1.2.2 _ test.1
  have tab := subst _ nw _ mw _ _ _ _ _ fq by' dh inv a t inj.1 cp
  have emb := inv.image_l Z src.omega edge.src edge.map crit nw mw fq bp dj
    a t (inj.1.mono_target_l low) (cp0_mono_l low cp)
  have seed := (fam.at_l Z au inj.1).test_l Z table ar dh
  have hit : M.mem D U ↔ M.mem a J := by
    have read := edge.trace _ mw _ inj D test.1
    refine ⟨fun du => ?_,fun aj => ?_⟩
    · haveₛ⟨_,W,dw,aw⟩ := read.mp ⟨U,au,du⟩
      exact edge.map.inject.1.1.2 _ _ _ dw dj ▸ aw
    · haveₛ⟨U',au',du⟩ := read.mpr ⟨ar,J,dj,aj⟩
      exact fam.unique _ _ _ au' au ▸ du
  exact tab.symm.trans (seed.symm.trans (hit.trans emb))

end YesMetaZFC.SetTheory.LargeCardinal
