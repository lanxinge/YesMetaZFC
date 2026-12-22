import YesMetaZFC.Model.SetTheory.Internal.QuotientInstructions
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 任意内部公式的名字翻译

在背景模型中按原程序的行号归纳。归纳命题允许接在任意已编好的前缀后，
使或非的两条引用可以依次编译。等号指令检查名字的值，允许同值异名。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω X R E Y S D J b s h n F r f g m G t H c e i j x y p q a : M.Domain}

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
    (sx : Smdl_d I c X R) (sy : Smdl_d I e Y S)
local_alias "U" => smdl_structure_l I (R := R) sx.2.1
local_alias "V" => smdl_structure_l I (R := S) sy.2.1
variable {l : Nat} {σ : Env V l} {v : Fin l → M.Domain}
    (space : M.IsFunctionSpace I D ω Y) (sw : M.mem s ω)
    (par : ∀ u, M.mem (v u) s ∧ ¬ M.mem (v u) b ∧ M.PairMember I (v u) (σ.bound u).val h)

variable {D₀ : UnarySchema l} {G₀ : BinarySchema l}
    (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => M.PairMember I p.val x.val J))
    (old : M.IsFunctionSpace I E ω X) (bs : M.MemberSubset b s)

include Z hw space sw par read old bs

theoremₛ sq_compile_l (equal : BinarySchema l)
    (eq : ∀ (p q : V.Domain) (x y : U.Domain), M.PairMember I p.val x.val J →
      M.PairMember I q.val y.val J → (equal.denote σ p q ↔ x.val = y.val))
    (prog : Sfm_d I ω n F) (bound : Sbound_d I F b) (rn : M.mem r n) :
    Sq_compile_d I ω X R E Y S D J b s h n F r := by
  let φ : UnarySchema 13 := {
    code := closedₛ (sq_compile_m (𝒞 := 𝒞)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
      (.bound 12) (.bound 13) .newest }
  let ρ : Env M 13 := ⟨fun i => [ω,X,R,E,Y,S,D,J,b,s,h,n,F].get i,fun _ => X⟩
  have sat t : φ.denote ρ t ↔ Sq_compile_d I ω X R E Y S D J b s h n F t :=
    readₛ sq_compile_sat_l I Z.1 ..
  obtain_dep ⟨T,ev⟩ := seval_exists_l I Z X R E F prog.2.1.1
  apply (sat r).mp (sfm_induction_l I Z prog φ ρ ?_ rn)
  intro r hr ih
  apply (sat r).mpr
  obtain_dep ⟨a,ra⟩ := (prog.2.1.2.2 r).mp hr
  rcases prog.2.2 r a ra with
    ⟨i,j,code,iw,jw⟩ | ⟨i,j,code,iw,jw⟩ | ⟨i,j,code,ir,jr⟩ | ⟨i,j,code,_,jr⟩
  · obtain ⟨ib,jb⟩ := bound.operands_l I ra code
    intro m G base
    obtain_dep ⟨m',H,t,ext,row⟩ := sq_binary_l I Z hw sy space sw par G₀ (bs _ ib) (bs _ jb) base
    refine ⟨m',H,t,ext,fun f fe g gd rel keep => ?_⟩
    obtain_dep ⟨x,xx,ix⟩ := ((old f).mp fe).2.2 i iw
    obtain_dep ⟨y,yx,jy⟩ := ((old f).mp fe).2.2 j jw
    obtain_dep ⟨p,py,ip⟩ := ((space g).mp gd).2.2 i iw
    obtain_dep ⟨q,qy,jq⟩ := ((space g).mp gd).2.2 j jw
    have edge := read.edge (x := ⟨p,py⟩) (y := ⟨q,qy⟩) (u := ⟨x,xx⟩) (v := ⟨y,yx⟩)
      (rel i ib x p ix ip) (rel j jb y q jy jq)
    exact (row g gd keep ⟨p,py⟩ ⟨q,qy⟩ ip jq).trans
      (edge.trans (ssat_rel_l I Z prog ev ra code old fe ix jy).symm)
  · obtain ⟨ib,jb⟩ := bound.operands_l I ra code
    intro m G base
    obtain_dep ⟨m',H,t,ext,row⟩ := sq_binary_l I Z hw sy space sw par equal (bs _ ib) (bs _ jb) base
    refine ⟨m',H,t,ext,fun f fe g gd rel keep => ?_⟩
    obtain_dep ⟨x,xx,ix⟩ := ((old f).mp fe).2.2 i iw
    obtain_dep ⟨y,yx,jy⟩ := ((old f).mp fe).2.2 j jw
    obtain_dep ⟨p,py,ip⟩ := ((space g).mp gd).2.2 i iw
    obtain_dep ⟨q,qy,jq⟩ := ((space g).mp gd).2.2 j jw
    have same := eq ⟨p,py⟩ ⟨q,qy⟩ ⟨x,xx⟩ ⟨y,yx⟩ (rel i ib x p ix ip) (rel j jb y q jy jq)
    exact (row g gd keep ⟨p,py⟩ ⟨q,qy⟩ ip jq).trans
      (same.trans (ssat_eq_l I Z prog ev ra code old fe ix jy).symm)
  · exact Sq_compile_d.nor_l I Z hw prog ra code ((sat i).mp (ih i ir)) ((sat j).mp (ih j jr))
  · exact Sq_compile_d.exists_l I Z hw sx sy space sw par read old bs prog ra code
      (bound.operands_l I ra code).1 ((sat j).mp (ih j jr))

omit Z hw space sw par old bs in
/-- 带标记结构的真正对象等号按普通隶属外延性读取。 -/
theoremₛ sq_equality_l {P} (kp : M.Models KP) (tr : M.TransitiveSet X) (model : Spred_d I c X P R) :
    ∃ equal : BinarySchema l, ∀ (p q : V.Domain) (x y : U.Domain),
      M.PairMember I p.val x.val J → M.PairMember I q.val y.val J →
        (equal.denote σ p q ↔ x.val = y.val) := by
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 1) (.bound 0)
  let a : Fin l → Term (l+2) := fun i => .bound i.succ.succ
  let w : Fin 2 → Term (l+2) := Fin.cases .newest (fun _ => .bound 1)
  obtain_dep ⟨f,cf,test⟩ := iq_translate_l.{u,u} D₀ G₀ (pr_base_m φ) (pr_base_closed_l _ (by simp [φ]))
    a w (fun _ => rfl) (Fin.cases rfl (fun _ => rfl))
  refine ⟨⟨closedₛ[cf] f⟩,fun p q x y px qy => ?_⟩
  let η : Env U 2 := ⟨Fin.cases y (fun _ => x),fun _ => x⟩
  simp only [schema_read]
  refine (test read ((σ.push p).push q) η (fun _ => rfl) (Fin.cases qy (fun _ => px))).trans ?_
  apply (pr_base_sat_l I kp model tr η φ (.atom ..)).trans
  exact Formula.satisfies_extensionalEq_iff_eq kp.1 ..

end YesMetaZFC.SetTheory.Internal
