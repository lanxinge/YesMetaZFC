import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameChart

/-! # 同时为一个公式的全部参数截面命名

在原名字表上保留 ⟨0,x⟩ 的值，用 ⟨1,p⟩ 复制任意旧名字 p，用
⟨2,⟨i,j,k⟩⟩ 表示以三个旧名字的值为参数的截面。故新表无需携带额外参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {ω X R E A a c U B f Q : M.Domain}

private def ra_four_l {α : Type u} (t x y z : α) : Fin 4 → α :=
  Fin.cases t (Fin.cases x (Fin.cases y (fun _ => z)))

private def Ra_row_d (X : M.Domain) (D : M.Domain → M.Domain → Prop)
    (P : (Fin 4 → M.Domain) → Prop) (p s : M.Domain) : Prop :=
  (∃ x, M.mem x X ∧ Ra_tag_d 0 X p x ∧ D s p) ∨
  (∃ i, M.mem i X ∧ Ra_tag_d 1 X p i ∧ D s i) ∨
  (∃ t, M.mem t X ∧ ∃ i, M.mem i X ∧ ∃ j, M.mem j X ∧ ∃ k, M.mem k X ∧
    Ra_tag_d 2 X p t ∧ Rd_triple_d t i j k ∧ P (ra_four_l i j k s))

variable (Z : M.Models ZF)
include Z

section
variable {b : Idf_base_m I} {D : M.Domain → M.Domain → Prop} {P : (Fin 4 → M.Domain) → Prop}

private theoremₛ ra_row_test_l (tr : M.TransitiveSet b.X) (hs : Spred_d I c b.X U b.R)
    (d : b.test D) (h : b.defines P) : b.test (Ra_row_d b.X D P) := by
  have tag := fun n {m} (i j : Fin m) => ra_idf_tag_l Z (b := b) tr hs n i j
  have base := ((tag 0 (1 : Fin 3) 0).and_l Z (d.use_l 2 1)).ex_l Z
  have copy := ((tag 1 (1 : Fin 3) 0).and_l Z (d.use_l 2 0)).ex_l Z
  -- k,j,i,t,p,s 的位置依次为 0 到 5。
  have test : b.defines (fun x : Fin 6 → M.Domain => P (ra_four_l (x 2) (x 1) (x 0) (x 5))) :=
    (h.rename_l (ra_four_l (2 : Fin 6) 1 0 5)).congr_l fun x _ =>
      Iff.of_eq (congrArg P (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  have triple := ra_idf_triple_l Z (b := b) tr hs (3 : Fin 6) 2 1 0
  have body := (tag 2 4 3).and_l Z (triple.and_l Z test)
  exact base.or_l Z (copy.or_l Z ((((body.ex_l Z).ex_l Z).ex_l Z).ex_l Z))

omit Z in
private theoremₛ ra_row_old_l (k : M.Models KP) {p x} (dx : M.mem x b.X)
    (tag : Ra_tag_d 0 b.X p x) (s : M.Domain) : Ra_row_d b.X D P p s ↔ D s p := by
  refine ⟨?_,fun h => .inl ⟨x,dx,tag,h⟩⟩
  rintro (⟨_,_,_,e⟩ | ⟨_,_,h,_⟩ | ⟨_,_,_,_,_,_,_,_,h,_⟩)
  · exact e
  · cases (tag.unique_l k h).1
  · cases (tag.unique_l k h).1

omit Z in
private theoremₛ ra_row_copy_l (k : M.Models KP) {p i} (ix : M.mem i b.X)
    (tag : Ra_tag_d 1 b.X p i) (s : M.Domain) : Ra_row_d b.X D P p s ↔ D s i := by
  refine ⟨?_,fun h => .inr (.inl ⟨i,ix,tag,h⟩)⟩
  rintro (⟨_,_,h,_⟩ | ⟨_,_,h,e⟩ | ⟨_,_,_,_,_,_,_,_,h,_⟩)
  · cases (tag.unique_l k h).1
  · exact (tag.unique_l k h).2.symm ▸ e
  · cases (tag.unique_l k h).1

omit Z in
private theoremₛ ra_row_new_l (K : M.Models KP) {p t i j k} (tx : M.mem t b.X)
    (ix : M.mem i b.X) (jx : M.mem j b.X) (kx : M.mem k b.X)
    (tag : Ra_tag_d 2 b.X p t) (triple : Rd_triple_d t i j k) (s : M.Domain) :
    Ra_row_d b.X D P p s ↔ P (ra_four_l i j k s) := by
  refine ⟨?_,fun h => .inr (.inr ⟨t,tx,i,ix,j,jx,k,kx,tag,triple,h⟩)⟩
  rintro (⟨_,_,h,_⟩ | ⟨_,_,h,_⟩ | ⟨_,_,_,_,_,_,_,_,h,w,e⟩)
  · cases (tag.unique_l K h).1
  · cases (tag.unique_l K h).1
  · obtain rfl := (tag.unique_l K h).2
    obtain ⟨rfl,rfl,rfl⟩ := triple.unique_l w
    exact e

/-- 在名字上判定外延值的有界性质。 -/
private theoremₛ ra_chart_test_l (tr : M.TransitiveSet B)
    (fn : M.IsSetFunctionFromTo I f b.X B) (onto : M.IsSetSurjectiveOnto I f b.X B)
    (edge : ∀ ⦃s t u v⦄, M.PairMember I s u f → M.PairMember I t v f → (D s t ↔ M.mem u v))
    (read : b.reads D) (ne : Nonempty {x // M.mem x B})
    {T : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (φ : Formula 1 4) (cl : φ.FreeClosed) (hd : φ.IsDelta0)
    (spec : ∀ ρ : Env M 4, Formula.satisfies ρ φ ↔ T (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)) :
    ∃ P, b.defines P ∧ ∀ ⦃s i j k t x y z⦄, M.PairMember I s t f → M.PairMember I i x f →
      M.PairMember I j y f → M.PairMember I k z f → (P (ra_four_l i j k s) ↔ T x y z t) := by
  let N := rt_model_l B ne
  let name (s : M.Domain) (y : N.Domain) := M.PairMember I s y.val f
  have total s (sx : M.mem s b.X) : ∃ y, name s y := by
    obtain_dep ⟨x,xb,sx⟩ := fn.2.2 s sx
    exact ⟨⟨x,xb⟩,sx⟩
  obtain_dep ⟨P,dp,val⟩ := Idf_base_m.interpret_l (N := N) Z read name total
    (fun y => onto y.val y.property) (fun _ _ _ _ su tv => edge su tv) φ cl
  refine ⟨P,dp,?_⟩
  intro s i j k t x y z st ix jy kz
  let u (x : M.Domain) (h : M.mem x B) : N.Domain := ⟨x,h⟩
  have v {i x} (h : M.PairMember I i x f) := fn.output_mem_of_pairMember h
  let ρ : Env N 4 := ⟨ra_four_l (u x (v ix)) (u y (v jy)) (u z (v kz)) (u t (v st)),fun _ => u t (v st)⟩
  have coords : ∀ l, name (ra_four_l i j k s l) (ρ.bound l) :=
    Fin.cases ix (Fin.cases jy (Fin.cases kz (fun _ => st)))
  exact (val _ ρ coords).trans ((rt_model_delta_l tr ne hd ρ).trans (spec _))

end
/-- 每个固定的有界公式同时给出 B 上所有三参数截面。 -/
theoremₛ Ra_chart_d.extend_l (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (hs : Spred_d I c X U R) (space : M.IsFunctionSpace I E ω X)
    (hw : M.IsOmega ω) (chart : Ra_chart_d I ω X R E B)
    {T : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (φ : Formula 1 4) (cl : φ.FreeClosed) (hd : φ.IsDelta0)
    (spec : ∀ ρ : Env M 4, Formula.satisfies ρ φ ↔ T (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)) :
    ∃ C, Ra_chart_d I ω X R E C ∧ M.MemberSubset B C ∧
      ∀ ⦃x y z⦄, M.mem x B → M.mem y B → M.mem z B →
        ∃ v, M.mem v C ∧ ∀ t, M.mem t v ↔ M.mem t B ∧ T x y z t := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨tr,sub,f,Q,pres,base⟩ := chart
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space pres.2.2.1
  let D := fun s t => M.PairMember I s t Q
  have rud := (ja_value_closed_l K oa lev).1
  have fn := pres.1
  have onto : M.IsSetSurjectiveOnto I f b.X B := pres.2.1
  have edge : ∀ ⦃s t u v⦄, M.PairMember I s u f → M.PairMember I t v f → (D s t ↔ M.mem u v) :=
    fun _ _ _ _ => pres.2.2.2 _ _ _ _
  obtain_dep ⟨u,ux⟩ := hs.1.2.1
  obtain_dep ⟨P,dp,val⟩ := ra_chart_test_l Z tr fn onto edge read
    ⟨⟨u,sub u ux⟩⟩ φ cl hd spec
  have d : b.test D := read.call_l Z 0 1
  have h := ra_row_test_l Z (ja_value_trans_l K lev) hs d dp
  obtain_dep ⟨C,g,L,new,cuts⟩ := idf_range_l Z tr fn onto edge d h
  have zero p (px : M.mem p b.X) x (xx : M.mem x b.X) (tag : Ra_tag_d 0 b.X p x) : M.PairMember I p x g := by
    obtain_dep ⟨v,_,pv⟩ := new.1.2.2 p px
    have eq : v = x := ra_cut_copy_l Z fn onto (cuts p v pv) (tr x (sub x xx))
      fun _ _ su => (ra_row_old_l (b := b) k xx tag _).trans (edge su (base p px x xx tag))
    exact eq ▸ pv
  have inc : M.MemberSubset B C := by
    intro x xb
    obtain_dep ⟨i,ix,iv⟩ := onto x xb
    obtain_dep ⟨p,px,tag⟩ := rud.tag_l k 1 ix
    obtain_dep ⟨v,vc,pv⟩ := new.1.2.2 p px
    have eq : v = x := ra_cut_copy_l Z fn onto (cuts p v pv) (tr x xb)
      fun _ _ su => (ra_row_copy_l (b := b) k ix tag _).trans (edge su iv)
    exact eq ▸ vc
  refine ⟨C,ra_chart_range_l fn new cuts sub inc zero,inc,?_⟩
  intro x y z xb yb zb
  obtain_dep ⟨i,ix,iv⟩ := onto x xb
  obtain_dep ⟨j,jx,jv⟩ := onto y yb
  obtain_dep ⟨l,lx,lv⟩ := onto z zb
  obtain_dep ⟨q,jl⟩ := (kp_pair_l k).total j l
  obtain_dep ⟨t,iq⟩ := (kp_pair_l k).total i q
  have triple : Rd_triple_d t i j l := ⟨q,jl,iq⟩
  have tx := rud .triple i j l ix jx lx t (rd_triple_value_l Z.1 triple)
  obtain_dep ⟨p,px,tag⟩ := rud.tag_l k 2 tx
  obtain_dep ⟨v,vc,pv⟩ := new.1.2.2 p px
  exact ⟨v,vc,ra_cut_read_l fn onto (cuts p v pv) fun _ _ su =>
    (ra_row_new_l (b := b) k tx ix jx lx tag triple _).trans (val su iv jv lv)⟩

end YesMetaZFC.SetTheory.InnerModel
