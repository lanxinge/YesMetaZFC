import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCoordinateTrace
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorCheck

/-! # 给定后继在原成员截面上的规范坐标 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "kp" => ZF.modelsKP Z

/-- 把给定后继的坐标换成临界点的原成员截面。
    重复坐标消除后仍使用原滤子，最终目标及指定后继箭头保持字面相同。 -/
theorem il_succ_normalize_l {ω c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (κX : M.mem κ X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (h : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀) :
    ∃ q D u Q W b G r C S j' ν',
      (∀ x, M.mem x D ↔ Rd_entry_d x κ R) ∧
      (∀ x y, Rd_entry_d x y u ↔ M.mem x D ∧ x = y) ∧
      Il_pos_generic_d X R κ J q H ∧ Il_rel_ultra_d I ω c X R κ H D u Q W b G r C S j' ∧
      Smdl_d I a₀ B₀ T₀ ∧ M.IsSetBijectionFromTo I ν' C B₀ ∧
      Smap_d I ω b a₀ C B₀ ν' ∧ It_comp_d j' ν' j₀ := by
  obtain_dep ⟨q,E,t,P,V,a,F,p,B,T,j,ν,gen,power,target,bij,rename,comp⟩ := h
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kX.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  let d : (smdl_structure_l I (R := R) src.2.1).Domain := ⟨κ,κX⟩
  obtain_dep ⟨ft,bd,ot,old,read,small⟩ := il_rel_ultra_read_l Z hw src κX kX th unif power
  have source : Rt_source_d I X R E t P := by
    obtain_dep ⟨_,_,_,h,_,_,_,_,_,_⟩ := power
    exact h
  obtain_dep ⟨D,u,cut,fu,idu⟩ := il_domain_coordinates_l Z (κ := κ) src
  have sub : M.MemberSubset D X := fun x hx => (src.2.2.2 x κ ((cut x).mp hx)).1
  have ftD := ft.retarget_l fun s x sx => (cut x).mpr (bd s x sx)
  have td x (xd : M.mem x D) := ot x ((cut x).mp xd)
  have ud s x (sx : Rd_entry_d s x u) : Rd_entry_d x κ R := by
    obtain ⟨hs,rfl⟩ := (idu s x).mp sx
    exact (cut s).mp hs
  have uOnto x (xκ : Rd_entry_d x κ R) : ∃ s, Rd_entry_d s x u :=
    ⟨x,(idu x x).mpr ⟨(cut x).mpr xκ,rfl⟩⟩
  obtain_dep ⟨ι,ei,id⟩ := smap_identity_l I Z (X := X) (c := c) hw
  have bi : M.IsSetBijectionFromTo I ι X X := ⟨ei.1,fun x hx => ⟨x,hx,(id x x).mpr ⟨hx,rfl⟩⟩⟩
  have chart s x y w (sx : Rd_entry_d s x t) (sy : Rd_entry_d s y t) (yw : Rd_entry_d y w u) :
      Rd_entry_d x w ι := by
    have eq := (fn0_function_l kp ft).1.2 s x y sx sy
    exact (id x w).mpr ⟨(ft.bound_l sx).2,eq.trans ((idu y w).mp yw).2⟩
  obtain_dep ⟨Q,W,sets,ultra,read',traces⟩ := il_trace_recode_l Z bi
    (fun _ _ _ _ xx aa => ei.relation_l I Z hw src src xx aa) ft fu ftD td chart gen.2.1 gen.2.1
    (fun a b eq => ((id a b).mp eq).2 ▸ Iff.rfl) source read old
  obtain_dep ⟨G,family,all⟩ := smdl_function_family_l Z src ext d fu ud
  have ne : ∃ g, M.mem g G := by
    obtain_dep ⟨x,hx⟩ := small.model.code.2.1
    obtain_dep ⟨f,fx⟩ := (small.model.map.range x).mp hx
    obtain_dep ⟨_,Y,k,fn,_⟩ := (small.family f).mp (small.model.map.projection.input_mem_of_pairMember fx)
    exact (all Y k fn).imp fun _ h => h.1
  obtain_dep ⟨b,r,C,S,model⟩ := rp_model_exists_l I Z ultra.base (fun g hg => ((family g).mp hg).1) ne R
  obtain_dep ⟨j',elem,rows⟩ := rc_constant_embedding_l Z hw src ext th d unif fu ud sets ultra family model
  have codeFamily : Rc_family_d I X R D κ u G := (rc_family_native_l I src.2.1 kX.1 d fu).mpr family
  have power' : Il_rel_ultra_d I ω c X R κ H D u Q W b G r C S j' :=
    ⟨fu,ud,uOnto,sets,ultra,read',codeFamily,model,elem,rows⟩
  obtain_dep ⟨_,_,_,_,_,large⟩ := il_rel_ultra_read_l Z hw src κX kX th unif power'
  have kk := (id κ κ).mpr ⟨κX,rfl⟩
  obtain_dep ⟨_,l,_,lb,le,_,_,square⟩ := il_rel_ult_iso_l Z hw src src ei bi kk ext ft fu bd ud ot uOnto
    (fn0_function_l kp ftD) (fun x hx => (td x hx).imp fun _ h => ⟨(ftD.bound_l h).1,h⟩)
    (fun s y x w sy sx yw => chart s x y w sx sy yw) old.base ultra.base traces small large
  obtain_dep ⟨k,kb,back⟩ := ZF.exists_inverseBijectionWithPairs Z I lb
  have ek := smap_of_iso_l I Z hw model.code small.model.code kb (fun x y s t xs yt =>
    (le.relation_l I Z hw small.model.code model.code ((back x s).mp xs) ((back y t).mp yt)).symm)
  obtain_dep ⟨ν',eν,spec⟩ := smap_comp_l I Z ek rename
  have bν : M.IsSetBijectionFromTo I ν' C B₀ := ⟨eν.1,fun y hy => by
    obtain_dep ⟨z,hz,zy⟩ := bij.2 y hy
    obtain_dep ⟨x,hx,xz⟩ := kb.2 z hz
    exact ⟨x,hx,(spec x y).mpr ⟨hx,z,xz,zy⟩⟩⟩
  have backConst {x y z} (xy : Rd_entry_d x y j) (xz : Rd_entry_d x z j') :
      Rd_entry_d z y k := by
    have hx := small.elementary.1.1.input_mem_of_pairMember xy
    exact (back z y).mpr (square x x y z ((id x x).mpr ⟨hx,rfl⟩) xy xz)
  have final : It_comp_d j' ν' j₀ := by
    refine ⟨comp.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨b,xb,by₀⟩ := (comp.2 x y).mp xy
      obtain_dep ⟨z,zC,xz⟩ := elem.1.1.2.2 x (small.elementary.1.1.input_mem_of_pairMember xb)
      exact ⟨z,xz,(spec z y).mpr ⟨zC,b,backConst xb xz,by₀⟩⟩
    · rintro ⟨z,xz,zy⟩
      obtain_dep ⟨_,b,zb,by₀⟩ := (spec z y).mp zy
      obtain_dep ⟨a,_,xa⟩ := small.elementary.1.1.2.2 x (elem.1.1.input_mem_of_pairMember xz)
      have eq := kb.1.1.1.2 z a b (backConst xa xz) zb
      exact (comp.2 x y).mpr ⟨b,eq ▸ xa,by₀⟩
  exact_pack ⟨q,D,u,Q,W,b,G,r,C,S,j',ν',cut,idu,gen,power',target,bν,eν,final⟩

/-- 可数行的原后继具有可数规范坐标和同一份有界检验中的可数赋值表。 -/
theorem il_succ0_normal_l {ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (κX : M.mem κ X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P)
    (codes : Scode_d I ω C) (sizeX : M.CardinalLessOrEqual I X ω) :
    Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀ ↔
      ∃ (u : Fin 12 → M.Domain) (v : Fin 8 → M.Domain),
        M.CardinalLessOrEqual I (u 1) ω ∧
        (∀ x, M.mem x (u 1) ↔ Rd_entry_d x κ R) ∧
        (∀ x y, Rd_entry_d x y (u 2) ↔ M.mem x (u 1) ∧ x = y) ∧
        (∀ i, M.CardinalLessOrEqual I (v i) ω) ∧
        Il_succ0_d kp ω L C X R κ J H a₀ B₀ T₀ j₀ u v := by
  constructor
  · intro h
    obtain_dep ⟨q,D,t,A,U,a,F,p,B,T,j,ν,cut,id,gen,power,target,bij,rename,comp⟩ :=
      il_succ_normalize_l Z hw src κX kX th unif h
    let u : Fin 12 → M.Domain := fun i => [q,D,t,A,U,a,F,p,B,T,j,ν].get i
    have dx : M.MemberSubset D X := fun x hx => (src.2.2.2 x κ ((cut x).mp hx)).1
    obtain_dep ⟨v,sv,check⟩ := il_succ0_archive_l Z hw src kX.1 prod ops codes sizeX (u := u)
      gen power target bij rename comp
    obtain_dep ⟨i,di⟩ := ZF.exists_inclusionInjection Z I dx
    obtain_dep ⟨f,xf⟩ := sizeX
    exact_pack ⟨u,v,ZF.exists_compositionInjection Z I di xf,cut,id,sv,check⟩
  · rintro ⟨u,v,_,_,_,_,check⟩
    exact check.read_l Z hw src kX.1 prod ops codes

end YesMetaZFC.SetTheory.Pmax
