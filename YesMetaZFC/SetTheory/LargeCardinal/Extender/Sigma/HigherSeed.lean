import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProgramFormula
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.DegreeLos
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax

/-! # 高次图程序的实际支撑取值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P i x y a b r V n z t h : M.Domain}
variable {H D F q p u v w β m E B J L Q s U G b' σ ν θ G' : M.Domain}
variable {K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act
variable (ht : Ra_height_d β Y) (dst : Rth_level_d k ω b Y β m E ν)
    (named : Eu_named_d k ω θ D σ act.quot.source.model)
include ht dst named

/-- 程序本身也可以是参数。目标解释的正是给定程序的求值关系。 -/
theoremₛ Eu_action_d.program_los_l {ps v : Fin 5 → M.Domain}
    (vals : ∀ i, Rd_entry_d (ps i) (v i) J) :
    Rg_program_d act.quot.target E ν (v 0) (v 1) (v 2) (v 3) (v 4) ↔
      Eu_true_d ω d L F ps (fun w => Rg_program_d act.quot.source.model D σ
        (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  have uq := act.quot
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have img := act.image_l Z ht uq.source.ready.2.layer.theory (fun _ h => h) dst
  haveₛ⟨φ,s1,hc,read⟩ := rg_program_formula_l Z
  have src := read (D := D) uq.source.model (ja_value_trans_l K lx) uq.source.amenable.1 sx
  have tgt := read (D := E) uq.target uq.collapse.transitive (uq.level_l Z).2.1 img.sub v
    (fun i => (uq.collapse.function.bound_l (vals i)).2)
  have line := act.degree_los_l Z ht dst named s1 hc vals
  have inside {e} (fe : Fn0_d L d e) {w : Fin 5 → M.Domain}
      (eval : ∀ i, Ew_value_d d L (ps i) e (w i)) (i : Fin 5) : M.mem (w i) X := by
    have node := (uq.raw.node _).mp (uq.collapse.function.bound_l (vals i)).1
    haveₛ⟨x,xx,_,one⟩ := node.value_l k fe
    exact one _ (eval i) ▸ xx
  exact tgt.symm.trans (line.trans
    ⟨fun h => Ew_big_d.mono_l h fun _ fe g w eval => (src w (inside fe eval)).mp (g w eval),
      fun h => Ew_big_d.mono_l h fun _ fe g w eval => (src w (inside fe eval)).mpr (g w eval)⟩)

/-- 高次代表在原支撑上的求值。程序与槽号逐点固定，图的任意赋值 t 只取常值像。 -/
theoremₛ Eu_action_d.high_seed_l (lv : M.MemberSubset L V) (yy : M.mem y Y) :
    ∃ t h a i u, Rd_entry_d t h j ∧ Rp_key_d k ω V a i u ∧
      ∀ z, M.mem z Y → (Rg_program_d act.quot.target E ν u z a i h ↔ z = y) := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := uq.order
  haveₛ⟨_,_,_,_,_,height,sub⟩ := uq.source.ready.2.layer.initial
  have sx : M.MemberSubset σ X := fun _ h => sub _ ((height _).mp h).1
  have sep := uq.source.separates_l Z uq.measures oa lx old
  have tr := ja_value_trans_l K lx
  have cx := uq.source.amenable.1
  have map := act.bounded_l Z
  haveₛ⟨r,rg,ry⟩ := uq.collapse.onto _ yy
  haveₛ⟨n,u,f,tag,nw,inj,fp,_⟩ := (uq.raw.node r).mp rg
  haveₛ⟨a,o,G',w,i,t,code,iw,tx,read⟩ := Rg_set_d.program_l Z hw oa lx uq.source.model
    uq.source.amenable sx ((uq.source.pool _).mp fp)
  haveₛ⟨h,_,th⟩ := map.inject.1.2.2 _ tx
  have aa := map.fixed_program_l Z hw tr cx tx code.1
  have ii := map.natural_l Z hw tr iw (cx.naturals_l Z hw tx _ iw)
  haveₛ⟨p,pu,seed⟩ := act.seeds nw inj
  haveₛ⟨q,qh,cq⟩ := act.diagonal th
  haveₛ⟨b',ba,cb⟩ := act.diagonal aa
  haveₛ⟨s,si,cs⟩ := act.diagonal ii
  have node {p a} (pa : Rd_entry_d p a J) := (uq.raw.node _).mp (uq.collapse.function.bound_l pa).1
  refine ⟨t,h,a,i,u,th,⟨o,G',w,n,code,iw,nw,fn0_function_l k (inj.1.mono_target_l lv)⟩,fun z zy => ?_⟩
  haveₛ⟨l,_,lz⟩ := uq.collapse.onto _ zy
  let ps : Fin 5 → M.Domain := fun j => [p,l,b',s,q].get j
  let v : Fin 5 → M.Domain := fun j => [u,z,a,i,h].get j
  have vals : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  have same := (uq.raw.equal_l Z hw uq.measures sep uq.collapse lz ry).trans (ew_cmp_iff_l true)
  have line {e x b} (fe : Fn0_d L d e) (px : Ew_value_d d L p e x) (lb : Ew_value_d d L l e b) :
      Rg_program_d uq.source.model D σ x b a i t ↔ Ew_value_d d L r e b := by
    haveₛ⟨_,xx,_,ux⟩ := (node pu).value_l k fe
    haveₛ⟨_,bx,_,ub⟩ := (node lz).value_l k fe
    have ct := (seed _ fe x).mp px
    refine (read _ _ (ux _ px ▸ xx) (ub _ lb ▸ bx)).trans (Iff.trans ?_ (Ew_value_d.read_l tag).symm)
    exact ⟨fun h => ⟨x,ct,h⟩,fun ⟨u,cu,h⟩ => cp0_unique_l Z.1 inj.1 fe cu ct ▸ h⟩
  refine (act.program_los_l Z ht dst named vals).trans (Iff.trans ?_ same.symm)
  constructor
  · intro yes
    refine Ew_big_d.mono_l yes fun e fe good b x lb rx => ?_
    haveₛ⟨v,_,pv,_⟩ := (node pu).value_l k fe
    have av := cb e fe
    have iv := cs e fe
    have qt := cq e fe
    have rb := (line fe pv lb).mp (good (fun j => [v,b,a,i,t].get j) (by rowₛ))
    exact (node ry).unique_l k fe rb rx
  intro yes
  refine yes.mono_l fun e fe eq v eval => ?_
  haveₛ⟨x,_,rx,_⟩ := (node ry).value_l k fe
  have hit : Ew_value_d d L r e (v 1) := (show v 1 = x from eq _ _ (eval 1) rx).symm ▸ rx
  have run := (line fe (eval 0) (eval 1)).mpr hit
  have av : a = v 2 := (node ba).unique_l k fe (cb e fe) (eval 2)
  have iv : i = v 3 := (node si).unique_l k fe (cs e fe) (eval 3)
  have tv : t = v 4 := (node qh).unique_l k fe (cq e fe) (eval 4)
  rw [av,iv,tv] at run
  exact run

end YesMetaZFC.SetTheory.LargeCardinal
