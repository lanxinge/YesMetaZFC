import YesMetaZFC.Model.SetTheory.Internal.DefinableProgram

/-! # 无参数内部二元关系

输入槽是模型中的两个不同自然数。其余变量任意，故一个已经编好的关系
可在下一次构造时作为原子关系反复调用。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  {ω X R E Q : M.Domain}

variable (e : Extensional M) in
/-- Q 在 (X,R) 上由模型内的单个公式判定。 -/
set_predicate Idf_rel_d / idf_rel_m (ω X R E Q) in M using I,e :=
  ⟪∃ n F t i j, Sfm_d(ω,n,F) ∧ t ∈ n ∧ i ∈ ω ∧ j ∈ ω ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧
    ∀ f ∈ E, ∀ x y, st_entry(i,x,f) → st_entry(j,y,f) →
      (Ssat_d(X,R,E,F,n,t,f) ↔ st_entry(x,y,Q))⟫

private set_predicate Idf_row_d / idf_row_m (X R E F n t i j x y) in M using I :=
  ⟪∃ f ∈ E, st_entry(i,x,f) ∧ st_entry(j,y,f) ∧ Ssat_d(X,R,E,F,n,t,f)⟫

variable (Z : M.Models ZF)
include Z

/-- 在已有两个编号之后再留两个相邻的空槽。 -/
theoremₛ idf_slots_l {i j} (hw : M.IsOmega ω) (iw : M.mem i ω) (jw : M.mem j ω) :
    ∃ a b s, M.mem a ω ∧ M.mem b ω ∧ a ≠ b ∧ M.mem s ω ∧
      M.mem i a ∧ M.mem j a ∧ M.mem a b ∧ M.mem b s := by
  let k := ZF.modelsKP Z
  have ow := hw.isOrdinal k
  have both : ∃ a, M.mem a ω ∧ M.mem i a ∧ M.mem j a := by
    rcases ow.compare_eq_l Z.1 iw jw with rfl | ij | ji
    · obtain_dep ⟨a,ia,aw⟩ := hw.1.2 i iw
      exact ⟨a,aw,ia.predecessor_mem,ia.predecessor_mem⟩
    · obtain_dep ⟨a,ja,aw⟩ := hw.1.2 j jw
      exact ⟨a,aw,(ja i).mpr (.inl ij),ja.predecessor_mem⟩
    · obtain_dep ⟨a,ia,aw⟩ := hw.1.2 i iw
      exact ⟨a,aw,ia.predecessor_mem,(ia j).mpr (.inl ji)⟩
  obtain_dep ⟨a,aw,ia,ja⟩ := both
  obtain_dep ⟨b,ab,bw⟩ := hw.1.2 a aw
  obtain_dep ⟨s,bs,sw⟩ := hw.1.2 b bw
  exact ⟨a,b,s,aw,bw,fun e => KP.mem_irrefl_d k b (e ▸ ab.predecessor_mem),sw,
    ia,ja,ab.predecessor_mem,bs.predecessor_mem⟩

omit Z in
theoremₛ Idf_rel_d.unpack_l (hw) (space : M.IsFunctionSpace I E ω X)
    (h : Idf_rel_d I ω X R E Q) :
    ∃ b : Idf_base_m I, b.ω = ω ∧ b.X = X ∧ b.R = R ∧ b.E = E ∧ b.reads (fun x y => M.PairMember I x y Q) := by
  obtain_dep ⟨n,F,t,i,j,hF,ht,hi,hj,ne,read⟩ := h
  exact ⟨⟨ω,X,R,E,n,F,t,i,j,hw,space,hF,ht,hi,hj,ne⟩,rfl,rfl,rfl,rfl,read⟩

/-- 原始关系由一条关系指令读取。 -/
theoremₛ idf_rel_self_l (hw : M.IsOmega ω) (X R : M.Domain) (space) : Idf_rel_d I ω X R E R := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨j,ij,jw⟩ := hw.1.2 i iw
  obtain_dep ⟨a,n,F,t,c,form,tc,op⟩ := sformula_rel_l I Z hw iw jw
  refine ⟨n,F,t,i,j,form.2.1,form.2.2,iw,jw,
    fun e => KP.mem_irrefl_d (ZF.modelsKP Z) j (e ▸ ij.predecessor_mem),?_⟩
  obtain_dep ⟨H,hH⟩ := seval_exists_l I Z X R E F form.2.1.2.1.1
  intro f fe x y ix jy
  balance [ssat_rel_l,form.2.1]

variable {I}

/-- 从两个自由变量上的编译证明实际分离二元图，并保存可再次调用的程序。 -/
theoremₛ Idf_base_m.defines.relation_l {b : Idf_base_m I} {P : M.Domain → M.Domain → Prop}
    (test : b.defines (fun x : Fin 2 → M.Domain => P (x 0) (x 1))) :
    ∃ Q, Idf_rel_d I b.ω b.X b.R b.E Q ∧ M.IsSetRelationOn I Q b.X ∧
      ∀ x y, M.mem x b.X → M.mem y b.X → (M.PairMember I x y Q ↔ P x y) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨i,j,s,iw,jw,ne,sw,ui,vi,ij,js⟩ := idf_slots_l Z b.omega b.left b.right
  let v : Fin 2 → M.Domain := Fin.cases i (fun _ => j)
  have ow := b.omega.isOrdinal k
  have js' := (ow.mem sw).transitive j js
  have ij' := (ow.mem jw).transitive i ij
  have diff {a c} (h : M.mem a c) : c ≠ a := fun e => KP.mem_irrefl_d k a (e ▸ h)
  have ok : b.slots s v := ⟨sw,js' _ (ij' _ ui),js' _ (ij' _ vi),Fin.cases
    ⟨js' _ ij,diff ui,diff vi⟩ (fun _ => ⟨js,diff (ij' _ ui),diff (ij' _ vi)⟩)⟩
  obtain_dep ⟨n,F,t,add,read⟩ := test b.start_l ok
  have eval f (fe : M.mem f b.E) x y (ix : M.PairMember I i x f) (jy : M.PairMember I j y f) :
      Ssat_d I b.X b.R b.E F n t f ↔ P x y := by
    let p : Fin 2 → M.Domain := Fin.cases x (fun _ => y)
    have args : ∀ l, M.PairMember I (v l) (p l) f := Fin.cases ix (fun _ => jy)
    exact read f fe p args
  let X := b.X
  let R := b.R
  let E := b.E
  obtainₛ Q,rel,edge := ⟪x,y ∈ X | Idf_row_d(X,R,E,F,n,t,i,j,x,y)⟫ using I
  have val x y (xx : M.mem x X) (yx : M.mem y X) : M.PairMember I x y Q ↔ P x y := by
    refine (edge x y).trans ⟨fun ⟨_,_,f,fe,ix,jy,h⟩ => (eval f fe x y ix jy).mp h,fun h => ?_⟩
    obtainₛ g,gn,gx := ⟪b.ω ↦ x⟫ using I via xx
    obtain_dep ⟨a,upd,an⟩ := senv_update_exists_l I Z gn jw yx
    have ix := (upd.2 i x).mpr (.inr ⟨ne,by balance via [gx,iw]⟩)
    have jy := (upd.2 j y).mpr (.inl ⟨rfl,rfl⟩)
    have ae := (b.space a).mpr an
    exact ⟨xx,yx,a,ae,ix,jy,(eval a ae _ _ ix jy).mpr h⟩
  refine ⟨Q,⟨n,F,t,i,j,add.program,add.root,iw,jw,ne,?_⟩,rel,val⟩
  intro f fe x y ix jy
  have fn := (b.space f).mp fe
  exact (eval f fe x y ix jy).trans
    (val x y (fn.output_mem_of_pairMember ix) (fn.output_mem_of_pairMember jy)).symm

end YesMetaZFC.SetTheory.Internal
