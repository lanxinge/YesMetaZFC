import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveLegTable

/-! # 原始末行的实际初等极限锥与普通可迭代性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 以原始末行本身为锥顶，原末腿的交换律和满覆盖使全部末腿初等。 -/
theorem Cl_prefix_scope_d.terminal_cone_l {ω z c κ J W R B D V e β T N G H C : M.Domain}
    {ne : ∃ x, M.mem x W} {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (hw : M.IsOmega ω) (βe : Rd_entry_d (w 10).val β e) (lim : M.IsLimitOrdinal β)
    (rlim : (smdl_structure_l I (R := R) ne).IsLimitOrdinal (w 10))
    (hist : Co_trans_history_d Z ω z c κ J β T N G H) (pre : Cl_prefix_tables_d Z ne w e N G H)
    (carrier : ∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d y (w 12).val R) :
    ∃ d S F, Res0_d S R C C ∧ It_cone_d I ω β N G d C S F ∧ Cl_terminal_table_d Z ne w e β N C F := by
  let L := smdl_structure_l I (R := R) ne
  have dst : Co_member0_d (w 11) (w 12) (w 13) := cert.2.2.2.2.1
  have last : Rd_entry_d (w 10) (w 11) (w 3) := cert.2.2.2.1
  have rmodel := ((co_member0_iff_l kp).mp dst).2.1
  obtain_dep ⟨S,cut⟩ := res0_exists_l K R C C
  obtain_dep ⟨d,tag⟩ := (I).total C S
  have nonempty : ∃ y, M.mem y C := by
    obtain_dep ⟨y,hy⟩ := rmodel.2.1
    exact ⟨y.val,(carrier y.val).mpr ⟨y.property,hy⟩⟩
  have target : Smdl_d I d C S :=
    ⟨tag,nonempty,(fun p hp => by
      obtain_dep ⟨x,_,y,_,tag⟩ := cut.2.1 p hp
      exact ⟨x,y,tag⟩),fun _ _ h => ⟨(cl_restrict_entry_l cut).mp h |>.1,(cl_restrict_entry_l cut).mp h |>.2.1⟩⟩
  obtain_dep ⟨F,table⟩ := scope.terminal_tables_l Z kp cert hist pre carrier
  have typed i f a X S₀ (if₀ : Rd_entry_d i f F) (ia : Rd_entry_d i a N) (src : Smdl_d I a X S₀) :
      M.IsSetInjectionFromTo I f X C ∧ ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
        (Rd_entry_d x y S₀ ↔ Rd_entry_d u v S) := by
    obtain_dep ⟨j,c,A,R₀,g,_,_,_,_,_,b,Y,T₀,_,_,_,ib,_,sm,term⟩ := table.read i f if₀
    have eq := hist.diagram.model_function.2 i b a ib ia
    obtain_dep ⟨eX,eS⟩ := smdl_unique_l I (eq ▸ sm).1 src
    subst Y T₀
    refine ⟨⟨term.fn,fun x y u xu yu => (term.atoms x y u u xu yu).1.mpr rfl⟩,?_⟩
    intro x y u v xu yv
    have xX := term.fn.input_mem_of_pairMember xu
    have yX := term.fn.input_mem_of_pairMember yv
    have uc := term.fn.output_mem_of_pairMember xu
    have vc := term.fn.output_mem_of_pairMember yv
    exact (sm.2 x y).trans ((and_iff_right xX).trans ((and_iff_right yX).trans
      ((term.atoms x y u v xu yv).2.trans ((cl_restrict_entry_l cut).trans
        ((and_iff_right uc).trans (and_iff_right vc))).symm)))
  have comm i j g f h (ij : It_map_d G i j g) (if₀ : Rd_entry_d i f F) (jh : Rd_entry_d j h F) :
      ∀ x y a, Rd_entry_d x y g → Rd_entry_d y a h → Rd_entry_d x a f := by
    obtain_dep ⟨u,c₀,X₀,S₀,f₀,_,uc,cm,uf,ui,d,A,R₀,_,xa,_,id,_,sm,term⟩ := table.read i f if₀
    obtain_dep ⟨v,c₁,X₁,S₁,f₁,_,vc,cn,vf,vj,b,Y,R₁,_,_,_,jb,_,sn,next⟩ := table.read j h jh
    obtain_dep ⟨k,l,p,_,kl,ki,lj,pg⟩ := (pre.arrow i j g).mp ij
    have ek : k = u := Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ ki ui)
    have el : l = v := Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ lj vj)
    have g₀ := hist.diagram.elementary i j g d A R₀ b Y R₁ ij id jb sm.1 sn.1
    exact fun x y a xy ya => scope.terminal_comp_l Z kp cert uc cm vc cn (ek ▸ el ▸ kl) uf vf xa pg term next
      xy ya (g₀.1.1.input_mem_of_pairMember xy)
  have cover y (hy : M.mem y C) : ∃ i f x, Rd_entry_d i f F ∧ Rd_entry_d x y f := by
    let y₀ : L.Domain := ⟨y,((carrier y).mp hy).1⟩
    have yN : L.mem y₀ (w 12) := ((carrier y).mp hy).2
    have ta := (cert.2.1 (w 10)).mpr (.inr (fun _ => Iff.rfl))
    obtain_dep ⟨k,hk,p,x,kp₀,xy⟩ := cert.1.2.2.2.2.2.read_l kp ta rlim last rmodel yN
    have kd := scope.initial.2 (w 10).val scope.height_mem k.val k.property hk
    obtain_dep ⟨i,_,ki⟩ := scope.iso.function.2.1 k.val kd
    have iβ := (cl_collapse_members_l Z ne scope.initial scope.iso βe i).mpr ⟨k,hk,ki⟩
    obtain ⟨f,if₀⟩ := (table.domain i).mp iβ
    obtain_dep ⟨l,c,X,R₀,g,_,lc,cm,lg,li,d,A,T₀,_,xa,_,_,_,_,term⟩ := table.read i f if₀
    have eq : k = l := Subtype.ext ((scope.iso.bijection_l K).1.2 _ _ _ ki li)
    have pg := cl_archive_leg_unique_l kp cert.1 (eq ▸ it_map0_iff_l.mpr kp₀) lg
    have xy : Rd_entry_d x y₀ g := pg ▸ xy
    have xX := (cl_archive_arrow_l kp cert.1 lc cm last dst lg).1.bound_l xy |>.1
    have xd := scope.initial.2 X.val (scope.iso.function.bound_l xa).1 x.val x.property xX
    obtain_dep ⟨a,_,ax⟩ := scope.iso.function.2.1 x.val xd
    have aA := (cl_collapse_members_l Z ne scope.initial scope.iso xa a).mpr ⟨x,xX,ax⟩
    exact ⟨i,f,a,if₀,(term.read a y).mpr ⟨aA,y₀.property,x,ax,xy⟩⟩
  have elem := co_limit_legs_l Z hw lim hist.diagram hist.linear target table.fn table.domain typed comm cover
  exact_pack ⟨d,S,F,cut,⟨⟨target,table.fn,table.domain,elem,comm⟩,cover⟩,table⟩

/-- 把相同的原始末行添入解码历史。可迭代性直接给出原关系的外部良基性。 -/
theorem cl_archive_terminal_wf_l {ω Ω z c κ J β T N G H d C S F R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal β) (oΩ : M.IsOrdinal Ω)
    (small : β = Ω ∨ M.mem β Ω) (iterable : Co_iterable_d Z ω Ω z c κ J)
    (hist : Co_trans_history_d Z ω z c κ J β T N G H)
    (cone : It_cone_d I ω β N G d C S F) (cut : Res0_d S R C C) :
    WellFounded (fun x y : {a // M.mem a C} => Rd_entry_d x.val y.val R) := by
  obtain_dep ⟨α,T',N',G',succ,diag,lin,steps,limits,models,_,_,last⟩ :=
    co_history_add_limit_l Z hw lim hist.diagram hist.linear hist.steps hist.limits cone
  have bounded i (hi : M.mem i α) : i = Ω ∨ M.mem i Ω := by
    rcases (succ i).mp hi with iβ | eq
    · exact .inr (small.elim (fun e => e ▸ iβ) (fun bΩ => oΩ.transitive β bΩ i iβ))
    · exact (Z.1.eq_of_same_members i β eq).symm ▸ small
  have wf := iterable α T' N' G' H bounded diag lin ((models z c).mpr (.inl hist.first))
    steps limits β d C S last cone.model
  exact Subrelation.wf (fun {x y} h => (cl_restrict_entry_l cut).mpr ⟨x.property,y.property,h⟩) wf

end YesMetaZFC.SetTheory.Pmax
