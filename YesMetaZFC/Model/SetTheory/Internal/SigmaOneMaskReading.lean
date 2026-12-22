import YesMetaZFC.Model.SetTheory.Internal.SigmaOneMask
import YesMetaZFC.Model.SetTheory.Internal.Support

/-! # 存在前缀的真值仅取决于未绑定的输入

一份满足矩阵的赋值可以同时给出所有存在见证。沿原指令向内读时，
先用最终赋值在当前槽的值作见证，即使下一次绑定覆盖该槽也无妨。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω c X Y A B D E F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n l f g h : M.Domain}

variable (e : Extensional M) in
set_predicate Sbc_keep_d / sbc_keep_m (b D f g) in M using e :=
  ⟪∀ i ∈ b, i ∉ D → ∀ y, rd_entry0_sat_l(i,y,f) ↔ rd_entry0_sat_l(i,y,g)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Sbc_path_d.read_l (tr : M.TransitiveSet U) (fu : M.mem F U)
    (form : Sfm_d I ω m F) (bound : Sbound_d I F b) (space : M.IsFunctionSpace I E ω X)
    (path : Sbc_path_d k U b m F q H) (row : Rd_entry_d r D H) (fe : M.mem f E) :
    Ssat_d I X R E F m r f ↔
      ∃ g, M.mem g E ∧ Sbc_keep_d b D f g ∧ Ssat_d I X R E F m q g := by
  have rm := (path.step_l tr fu row).1
  obtain_dep ⟨V,ev⟩ := seval_exists_l I Z X R E F form.2.1.1
  apply (form.2.1.1.mem rm).inductionWithin (fun s => ∀ D, Rd_entry_d s D H → ∀ f, M.mem f E →
    (Ssat_d I X R E F m s f ↔ ∃ g, M.mem g E ∧ Sbc_keep_d b D f g ∧ Ssat_d I X R E F m q g))
    ?_ ?_ D row f fe
  · obtainₛ A,read := ⟪s ∈ r | ¬ (∀ D, rd_entry0_sat_l(s,D,H) → ∀ f ∈ E,
      Ssat_d(X,R,E,F,m,s,f) ↔ ∃ g ∈ E, Sbc_keep_d(b,D,f,g) ∧ Ssat_d(X,R,E,F,m,q,g))⟫ using I
    exact ⟨A,read⟩
  intro s _ _ ih D sd f fe
  obtain ⟨sm,_,step⟩ := path.step_l tr fu sd
  rcases step with ⟨rfl,zero⟩ | ⟨i,_,j,js,P,_,⟨w,sw,op⟩,jp,add⟩
  · refine ⟨fun yes => ⟨f,fe,fun _ _ _ _ => Iff.rfl,yes⟩,?_⟩
    rintro ⟨g,ge,keep,yes⟩
    exact (ssat_agree_l I Z form bound space sm fe ge (fun j x jb => keep j jb (zero j) x)).mpr yes
  · have low := ih j js P jp
    have iw := ((form.2.2 _ _ sw).refs_l I k op).1
    rw [ssat_exists_l I Z form ev sw op fe]
    constructor
    · rintro ⟨x,h,xx,up,yes⟩
      obtain_dep ⟨g,ge,keep,hit⟩ := (low h ((space h).mpr (up.function_l I ((space f).mp fe) iw xx))).mp yes
      refine ⟨g,ge,fun a ab ad y => ?_,hit⟩
      have ne : a ≠ i := fun eq => ad (eq.symm ▸ add.1)
      have ap : ¬ M.mem a P := fun h => ad (add.2.1 a h)
      exact ((up.2 a y).trans
        ⟨fun h => h.elim (fun e => (ne e.1).elim) And.right,fun h => .inr ⟨ne,h⟩⟩).symm.trans (keep a ab ap y)
    · rintro ⟨g,ge,keep,hit⟩
      have gn := (space g).mp ge
      obtain_dep ⟨x,xx,ix⟩ := gn.2.2 i iw
      obtain_dep ⟨h,up,hf⟩ := senv_update_exists_l I Z ((space f).mp fe) iw xx
      refine ⟨x,h,xx,up,(low h ((space h).mpr hf)).mpr ⟨g,ge,fun a ab ap y => ?_,hit⟩⟩
      by_cases eq : a = i
      · subst a
        exact (up.2 i y).trans ⟨fun h => h.elim (fun e => e.2.symm ▸ ix) (fun e => (e.1 rfl).elim),
          fun iy => .inl ⟨rfl,gn.1.2 _ _ _ iy ix⟩⟩
      · have ad : ¬ M.mem a D := fun h => (add.2.2 a h).elim ap eq
        exact ((up.2 a y).trans ⟨fun h => h.elim (fun e => (eq e.1).elim) And.right,
          fun h => .inr ⟨eq,h⟩⟩).trans (keep a ab ad y)

end YesMetaZFC.SetTheory.Internal
