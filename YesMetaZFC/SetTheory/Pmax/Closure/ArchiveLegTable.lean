import YesMetaZFC.SetTheory.Pmax.Closure.ArchivePrefix
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveEndpoint

/-! # 把原始末行的每一条旧腿收进同一实际函数表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private noncomputable def cl_raw_value_m : Formula 1 6 :=
  .conj (it_map0_m (.bound 0) (.bound 1) (.bound 2) (.bound 5))
    (rd_entry0_m (.bound 3) (.bound 4) (.bound 5))

private theorem cl_raw_value_closed_l : cl_raw_value_m.FreeClosed :=
  ⟨it_map0_m_freeClosed _ _ _ _ rfl rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩

private noncomputable def cl_raw_value_terms_l : Fin 6 → Term 13 :=
  fun i => [.bound 10,.bound 2,.bound 11,.newest,.bound 5,.bound 1].get i

private noncomputable def cl_tag_eval_l : BinarySchema 6 := {
  code := closedₛ[by
    refine ⟨⟨rfl,rfl⟩,kpair0_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
    refine_pack ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
    exact rr_rel_closed_l kpair_convention_l cl_raw_value_m cl_raw_value_closed_l _ _ _ rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))] .conj (.mem .newest (.bound 7)) <| .existsE <| .existsE <|
    .conj (kpair0_m (.bound 3) (.bound 1) .newest) <|
      Formula.existsMem (.bound 5) <| Formula.existsMem (.bound 6) <| Formula.existsMem (.bound 7) <|
        .conj (rd_entry0_m (.bound 2) (.bound 4) (.bound 7)) <|
          .conj (rd_entry0_m .newest (.bound 3) (.bound 7))
            (rr_rel_m kpair_convention_l cl_raw_value_m (.bound 8) (.bound 9) cl_raw_value_terms_l) }

private theorem cl_tag_eval_sat_l {W R e C : M.Domain} (ne : ∃ x, M.mem x W)
    (kp : (smdl_structure_l I (R := R) ne).Models KP)
    (G b : (smdl_structure_l I (R := R) ne).Domain) (cw : M.MemberSubset C W)
    (u y : M.Domain) :
    cl_tag_eval_l.denote ⟨fun i => [e,W,R,G.val,b.val,C].get i,fun _ => W⟩ u y ↔
      ∃ hy : M.mem y C, ∃ i x, KPair_d M u i x ∧
        ∃ k f a : (smdl_structure_l I (R := R) ne).Domain,
          Rd_entry_d k.val i e ∧ Rd_entry_d a.val x e ∧ It_map0_d G k b f ∧
            Rd_entry_d a ⟨y,cw y hy⟩ f := by
  let L := smdl_structure_l I (R := R) ne
  let ρ : Env M 6 := ⟨fun i => [e,W,R,G.val,b.val,C].get i,fun _ => W⟩
  have value i x (k f a : L.Domain) (hy : M.mem y C) :
      Formula.satisfies (((((((ρ.push u).push y).push i).push x).push k.val).push f.val).push a.val)
        (rr_rel_m kpair_convention_l cl_raw_value_m (.bound 8) (.bound 9) cl_raw_value_terms_l) ↔
      It_map0_d G k b f ∧ Rd_entry_d a ⟨y,cw y hy⟩ f := by
    let ρ' : Env L 6 := ⟨fun i => [G,k,b,a,⟨y,cw y hy⟩,f].get i,fun _ => G⟩
    refine (rr_rel_sat_l I ne cl_raw_value_m cl_raw_value_closed_l ρ' _ (.bound 8) (.bound 9)
      cl_raw_value_terms_l rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))).trans ?_
    exact (Formula.satisfies_conj_iff ..).trans (and_congr
      (it_map0_sat_l kp.1 ρ' (.bound 0) (.bound 1) (.bound 2) (.bound 5))
      (rd_entry0_sat_l kp.1 ρ' (.bound 3) (.bound 4) (.bound 5)))
  change cl_tag_eval_l.denote ρ u y ↔ _
  simp only [cl_tag_eval_l,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
  constructor
  · rintro ⟨hy,i,x,tag,k,kw,f,fw,a,aw,ki,ax,sat⟩
    exact_pack ⟨hy,i,x,tag,⟨k,kw⟩,⟨f,fw⟩,⟨a,aw⟩,ki,ax,(value i x ⟨k,kw⟩ ⟨f,fw⟩ ⟨a,aw⟩ hy).mp sat⟩
  · rintro ⟨hy,i,x,tag,k,f,a,ki,ax,h⟩
    exact_pack ⟨hy,i,x,tag,k.val,k.property,f.val,f.property,a.val,a.property,ki,ax,(value i x k f a hy).mpr h⟩

/-- 末腿表中的每张实际函数都由相应原档案的末腿逐点给定。 -/
structure Cl_terminal_table_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain) (e β N C F : M.Domain) : Prop where
  fn : M.IsSetFunction I F
  domain : M.IsDomainOf I β F
  read : ∀ i g, Rd_entry_d i g F →
    ∃ j c X S f : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem j (w 10) ∧ Rd_entry_d j c (w 3) ∧ Co_member0_d c X S ∧
      It_map0_d (w 4) j (w 10) f ∧ Rd_entry_d j.val i e ∧
      ∃ d A T, Rd_entry_d c.val d e ∧ Rd_entry_d X.val A e ∧ Rd_entry_d S.val T e ∧
        Rd_entry_d i d N ∧ M.TransitiveSet A ∧ Smem_d I d A T ∧ Cl_terminal_leg_d Z ne e A C f g

/-- 在所有早期行的实际带标签并上统一收集原末腿的值，再按原阶段读取函数表。 -/
theorem Cl_prefix_scope_d.terminal_tables_l {ω z c κ J W R B D V e β T N G H C : M.Domain}
    {ne : ∃ x, M.mem x W} {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (hist : Co_trans_history_d Z ω z c κ J β T N G H) (pre : Cl_prefix_tables_d Z ne w e N G H)
    (carrier : ∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d y (w 12).val R) :
    ∃ F, Cl_terminal_table_d Z ne w e β N C F := by
  let L := smdl_structure_l I (R := R) ne
  have cw : M.MemberSubset C W := fun y hy => ((carrier y).mp hy).1
  obtain_dep ⟨A,s,L₀,tags⟩ := it_tags_l Z β N
  obtain ⟨C₀,Cn⟩ := hist.diagram.family_l Z
  have stage i (hi : M.mem i β) :
      ∃ j c X S f : L.Domain, L.mem j (w 10) ∧ Rd_entry_d j c (w 3) ∧ Co_member0_d c X S ∧
        It_map0_d (w 4) j (w 10) f ∧ Rd_entry_d j.val i e ∧
        ∃ d A T g, Rd_entry_d c.val d e ∧ Rd_entry_d X.val A e ∧ Rd_entry_d S.val T e ∧
          Rd_entry_d i d N ∧ M.TransitiveSet A ∧ Smem_d I d A T ∧ Cl_terminal_leg_d Z ne e A C f g := by
    obtain_dep ⟨d,id⟩ := (hist.diagram.model_domain i).mp hi
    obtain_dep ⟨j,c,jβ,jc,ji,cd⟩ := (pre.model i d).mp id
    have ja := (cert.2.1 j).mpr (.inl jβ)
    have ta := (cert.2.1 (w 10)).mpr (.inr (fun _ => Iff.rfl))
    obtain_dep ⟨X,_,S,_,ch,_⟩ := cert.1.2.1 j ja c (cert.1.1.2.1.bound_l jc).2 jc
    obtain_dep ⟨f,jf⟩ := cl_archive_leg_l kp cert.1 ta (.inr jβ)
    obtain_dep ⟨d',A,T,cd',xa,st,tr,sm,_⟩ := scope.chart_read_l Z kp jβ jc ch
    have eq := (fn0_function_l K scope.iso.function).1.2 c.val d' d cd' cd
    obtain_dep ⟨g,gg⟩ := scope.terminal_leg_l Z kp cert carrier jc ch jf xa
    exact_pack ⟨j,c,X,S,f,jβ,jc,ch,jf,ji,d,A,T,g,cd,xa,st,id,tr,eq ▸ sm,gg⟩
  let ρ : Env M 6 := ⟨fun i => [e,W,R,(w 4).val,(w 10).val,C].get i,fun _ => W⟩
  have sat u y := cl_tag_eval_sat_l Z (e := e) ne kp (w 4) (w 10) cw u y
  have value {i f : L.Domain} {j b Y T g : M.Domain}
      (leg : It_map0_d (w 4) i (w 10) f) (ij : Rd_entry_d i.val j e) (jb : Rd_entry_d j b N)
      (src : Smdl_d I b Y T) (terminal : Cl_terminal_leg_d Z ne e Y C f g)
      {u x y : M.Domain} (uA : M.mem u A) (tag : KPair_d M u j x) :
      cl_tag_eval_l.denote ρ u y ↔ Rd_entry_d x y g := by
    constructor
    · intro hy
      obtain_dep ⟨hy,k,v,tag',i',f',a,ki,av,if₀,fy⟩ := (sat u y).mp hy
      obtain_dep ⟨ei,ex⟩ := kpair_injective_l M tag' tag
      subst k v
      have eq : i' = i := Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ ki ij)
      have fe := cl_archive_leg_unique_l kp cert.1 (eq ▸ if₀) leg
      exact (terminal.read x y).mpr ⟨(ep_at_read_l Cn jb src.1).mp (tags.at_l uA tag),cw y hy,a,av,fe ▸ fy⟩
    · intro hy
      obtain_dep ⟨_,yw,a,ax,ay⟩ := (terminal.read x y).mp hy
      exact (sat u y).mpr ⟨terminal.fn.output_mem_of_pairMember hy,j,x,tag,i,f,a,ij,ax,leg,ay⟩
  obtain_dep ⟨r,_,rr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I cl_tag_eval_l ρ (source := A) (target := C)
    (fun u uA => by
      obtain_dep ⟨i,x,hi,tag,_⟩ := (tags.nodes u).mp uA
      obtain_dep ⟨j,c,X,S,f,_,_,_,jf,ji,d,Y,T,g,_,_,_,id,_,sm,term⟩ := stage i hi
      have xY := (ep_at_read_l Cn id sm.1.1).mp (tags.at_l uA tag)
      obtain_dep ⟨y,_,xy⟩ := term.fn.2.2 x xY
      exact ⟨y,(value jf ji id sm.1 term uA tag).mpr xy⟩)
    (fun u uA y y' h h' => by
      obtain_dep ⟨i,x,hi,tag,_⟩ := (tags.nodes u).mp uA
      obtain_dep ⟨j,c,X,S,f,_,_,_,jf,ji,d,Y,T,g,_,_,_,id,_,sm,term⟩ := stage i hi
      have spec y := value jf ji id sm.1 term (y := y) uA tag
      exact term.fn.1.2 x y y' ((spec y).mp h) ((spec y').mp h'))
    (fun u y _ h => ((sat u y).mp h).1)
  have project {i d Y T g : M.Domain} {j f : L.Domain} (jf : It_map0_d (w 4) j (w 10) f)
      (ji : Rd_entry_d j.val i e) (id : Rd_entry_d i d N) (sm : Smdl_d I d Y T)
      (term : Cl_terminal_leg_d Z ne e Y C f g) (hi : M.mem i β) : It_project_d r i g := by
    refine ⟨term.fn.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨u,tag⟩ := (I).total i x
      have uA := (tags.nodes u).mpr ⟨i,x,hi,tag,(ep_at_read_l Cn id sm.1).mpr (term.fn.input_mem_of_pairMember xy)⟩
      exact ⟨u,tag,(rr u y).mpr ⟨uA,(value jf ji id sm term uA tag).mpr xy⟩⟩
    · rintro ⟨u,tag,uy⟩
      obtain_dep ⟨uA,hy⟩ := (rr u y).mp uy
      exact (value jf ji id sm term uA tag).mp hy
  obtain_dep ⟨F,fn,dom,ff⟩ := it_projects_l Z (B := β) (r := r) (fun i hi => by
    obtain_dep ⟨j,c,X,S,f,_,_,_,jf,ji,d,Y,T,g,_,_,_,id,_,sm,term⟩ := stage i hi
    exact ⟨g,project jf ji id sm.1 term hi⟩)
  refine ⟨F,fn,dom,fun i g ig => ?_⟩
  obtain_dep ⟨hi,pg⟩ := (ff i g).mp ig
  obtain_dep ⟨j,c,X,S,f,jβ,jc,ch,jf,ji,d,Y,T,g',cd,xy,st,id,tr,sm,term⟩ := stage i hi
  have eq := (project jf ji id sm.1 term hi).unique_l Z.1 pg
  exact_pack ⟨j,c,X,S,f,jβ,jc,ch,jf,ji,d,Y,T,cd,xy,st,id,tr,sm,eq ▸ term⟩

end YesMetaZFC.SetTheory.Pmax
