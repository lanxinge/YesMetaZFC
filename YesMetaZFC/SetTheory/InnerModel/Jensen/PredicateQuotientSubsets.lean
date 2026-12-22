import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable
import YesMetaZFC.Model.SetTheory.Internal.QuotientApplication
import YesMetaZFC.Model.SetTheory.Internal.SeparationHull

/-! # 名字解释搬运内部可定义子集

原结构用谓词标记和纯隶属表达对象的等号。只在共同的输入域上要求
有可定义的取名图。其余参数、量词见证均可用任意对应名字。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (Z : M.Models ZF) {ω X Y c R Q e S J A B : M.Domain} (hw : M.IsOmega ω)
    (sx : Spred_d I c X Q R) (sy : Smdl_d I e Y S)
local_alias "U" => smdl_structure_l I (R := R) sx.1.2.1
local_alias "V" => smdl_structure_l I (R := S) sy.2.1
local_alias "k" => ZF.modelsKP Z
variable {l : Nat} {σ : Env V l} {D₀ : UnarySchema l} {G₀ : BinarySchema l}
    (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => M.PairMember I p.val x.val J))
include Z hw read

theoremₛ Ra_def_subset_d.quotient_l (tx : M.TransitiveSet X) (ax : M.MemberSubset A X)
    (ay : M.MemberSubset A Y) (φ : BinarySchema 2) (π : Env V 2)
    (column : ∀ x (h : M.mem x A), (∃ p, φ.denote π ⟨x,ay x h⟩ p) ∧
      ∀ p, φ.denote π ⟨x,ay x h⟩ p → M.PairMember I p.val x J)
    (orig : Ra_def_subset_d I ω c X A B) : Ra_def_subset_d I ω e Y A B := by
  obtain_dep ⟨a,n,F,r,w,T,u,i,form,ww,seq,ux,iw,cut⟩ := orig
  obtain_dep ⟨b,bw,bound,ib,_⟩ := sbound_above_l I Z hw form.2.1 iw iw
  obtainₛ E,old := ⟪ω ⟶ X⟫ using I
  obtainₛ D,space := ⟪ω ⟶ Y⟫ using I
  obtain_dep ⟨f,fill,ff⟩ := senv_fill_exists_l I Z (ω := ω) seq ux
  obtain_dep ⟨g,gd,rel⟩ := sq_initial_l I Z hw space bw ff (J := J)
    (fun x xx => (read.onto ⟨x,xx⟩).elim fun p h => ⟨p.val,p.property,h⟩) sy.2.1
  let τ := (σ.push (π.bound 1)).push (π.bound 0)
  obtain_dep ⟨s,h,sw,bs,hd,agree,v,params⟩ :=
    sq_parameters_l I Z hw space bw gd (fun i => (τ.bound i).val) (fun i => (τ.bound i).property)
  have par i := params (Fin.succ (Fin.succ i))
  let slots : Fin 2 → M.Domain := Fin.cases (v 0) (fun _ => v 1)
  have cols : ∀ j, M.mem (slots j) s ∧ ¬ M.mem (slots j) b ∧ M.PairMember I (slots j) (π.bound j).val h :=
    Fin.cases (params 0) (Fin.cases (params 1) (fun i => i.elim0))
  obtain_dep ⟨eq,same⟩ := sq_equality_l I sx.1 sy read k tx sx
  have body := sq_compile_l I Z hw sx.1 sy space sw (σ := σ) (v := fun i => v i.succ.succ)
    par read old bs eq same form.2.1 bound form.2.2
  obtain_dep ⟨m,G,t,prog,tm,law⟩ := fillₛ body.apply_l via [form.2.1, (old f).mpr ff, rel.congr_l I agree, φ]
  -- 仅保留译文所需的有限段，输入槽取 s。
  obtain_dep ⟨a',tag⟩ := I.total G t
  have form' : Sformula_d I ω a' m G t := ⟨tag,prog,tm⟩
  obtainₛ L,res := ⟪h ↾ s⟫ using I
  have ss := (hw.isOrdinal k).transitive s sw
  have fn := res.isSetFunctionFromTo ((space h).mp hd) ss
  obtain_dep ⟨y,yy⟩ := sy.2.1
  obtain_dep ⟨p,pad,fp⟩ := senv_fill_exists_l I Z (ω := ω) fn yy
  have match' := senv_fill_agree_l I ss res pad
  refine ⟨a',m,G,t,s,L,y,s,form',sw,fn,yy,sw,fun x => (cut x).trans (and_congr_right fun xa => ?_)⟩
  obtain_dep ⟨f',uf,_⟩ := senv_update_exists_l I Z ff iw (ax x xa)
  obtain_dep ⟨g',ug,fg⟩ := senv_update_exists_l I Z fp sw (ay x xa)
  have ag : Senv_agree_d I s h g' := by
    intro j z js
    have ne : j ≠ s := fun eq => KP.mem_irrefl_d k s (eq ▸ js)
    exact (match' j z js).trans ⟨fun h => (ug.2 j z).mpr (.inr ⟨ne,h⟩),
      fun h => ((ug.2 j z).mp h).elim (fun e => (ne e.1).elim) And.right⟩
  rw [ssk_wit_decode_l I Z.1 ww seq fill uf,ssk_wit_decode_l I Z.1 sw fn pad ug,
    satisfies_decode_l I Z.1 sx.1 form old,satisfies_decode_l I Z.1 sy form' space]
  exact (law x (ax _ xa) (ay _ xa) (column x xa).1 (column x xa).2 f' g' uf
    ((space g').mpr fg) ag ((ug.2 s x).mpr (.inl ⟨rfl,rfl⟩))).symm

end YesMetaZFC.SetTheory.InnerModel
