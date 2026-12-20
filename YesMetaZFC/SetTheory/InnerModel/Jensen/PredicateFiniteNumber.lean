import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTerm

/-! # Jensen 层内的有限列编号

对模型自己的长度作归纳。每次用同一张配对图，把前缀的编号与最后一项合并。
不要求层中有全部有限长度的编号族，也不要求极限界是基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {A a C D X κ ω n : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal a) (lev : Ja_value_d A a C)
include oa lev

/-- 由层内两个集合构造包含映射的图。 -/
theoremₛ ja_inclusion_l (dc : M.mem D C) (kc : M.mem κ C) (sub : M.MemberSubset D κ) :
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo I f D κ ∧ ∀ x, M.mem x D → Rd_entry_d x x f := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => C⟩
  have eq x y : φ.toBinarySchema.denote ρ x y ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fc,fn,read⟩ := ja_uniform_l Z oa lev dc kc φ ρ (fun i => i.elim0)
    (fun x hx => ⟨x,sub x hx,(eq x x).mpr rfl⟩)
  refine ⟨f,fc,⟨fn0_function_l k fn,fun x y z xz yz =>
    ((eq z x).mp (read x z xz)).symm.trans ((eq z y).mp (read y z yz))⟩,?_⟩
  intro x hx
  obtain_dep ⟨y,_,xy⟩ := fn.2.1 x hx
  exact (eq y x).mp (read x y xy) ▸ xy

private set_predicate Ra_fs_label_d / ra_fs_label_m (g a κ Q h n X E f) bound in M :=
  ⟪∃ t ∈ E, ∃ x ∈ X, ∃ i ∈ κ, Ra_fs_append_d(n,t,g,x) ∧ rd_entry0_sat_l(t,i,f) ∧
    Ra_label_d(Q,h,i,x,a)⟫

variable (l : M.Models KP) in
private set_predicate Ra_fs_into_d / ra_fs_into_m (n C X κ) bound in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ E ∈ C, ∃ f ∈ C, Formula.satisfies_isFunctionSpace_iff(E,n,X) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,E,κ)⟫

/-- 一切取值于 X ⊆ κ 的内部 n 元列，在原层里可以单射到 κ。 -/
theoremₛ ja_finite_into_l (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (kc)
    (xc : M.mem X C) (sub : M.MemberSubset X κ) (nw : M.mem n ω) :
    ∃ E f, M.mem E C ∧ M.mem f C ∧ M.IsFunctionSpace I E n X ∧ M.IsSetInjectionFromTo I f E κ := by
  obtain_dep ⟨Q,h,qc,hc,sq,inj⟩ := fillₛ ja_square_into_l via [lim]
  have pair : Ra_pairing_d k κ Q h := ⟨sq,inj⟩
  let ψ : UnarySchema 3 := ⟨closedₛ ra_fs_into_m⟩
  let σ : Env M 3 := ⟨fun j => [C,X,κ].get j,fun _ => C⟩
  have read b : ψ.denote σ b ↔ Ra_fs_into_d k b C X κ := readₛ ra_fs_into_sat_l k _
  have step : ∀ b, M.mem b ω → ψ.denote σ b := by
    refine hw.induction _ (ZF.separation_exists_d Z ψ σ ω) ?_ ?_
    · intro e he
      obtain_dep ⟨E,ec,space⟩ := ja_finite_space_l Z hw oa lev xc (hw.empty_mem_l Z.1 he)
      have low : M.MemberSubset E κ := by
        intro g ge
        have fn := (space g).mp ge
        apply lim.1.empty_mem_of_nonempty k lim.2.1
        intro p pg
        obtain_dep ⟨i,x,tag⟩ := fn.1.1 p pg
        exact he i (fn.input_mem_of_pairMember ⟨p,tag,pg⟩)
      obtain_dep ⟨f,fc,hf,_⟩ := ja_inclusion_l Z oa lev ec kc low
      exact (read e).mpr ⟨E,ec,f,fc,space,hf⟩
    · intro b bw ih s bs
      obtain_dep ⟨E,ec,f,fc,sp,hf⟩ := (read b).mp ih
      obtain_dep ⟨s',bs',sw⟩ := hw.1.2 b bw
      obtain rfl := bs'.eq Z.1 bs
      obtain_dep ⟨F,gc,sg⟩ := fillₛ ja_finite_space_l via [xc,sw]
      obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
      have bc := ja_natural_mem_l Z lev xc ((nat b).mp ((hw'.eq_l Z.1 hw).symm ▸ bw))
      let φ : Delta0BinarySchema 7 := {
        code := closedₛ ra_fs_label_m
        delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (ra_fs_append_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (ra_label_delta_l ..))))) }
      let ρ : Env M 7 := ⟨fun j => [κ,Q,h,b,X,E,f].get j,fun _ => C⟩
      have sat a g : φ.toBinarySchema.denote ρ a g ↔ Ra_fs_label_d g a κ Q h b X E f :=
        readₛ ra_fs_label_sat_l Z.1 _
      obtain_dep ⟨r,rc,fn,val⟩ := ja_uniform_l Z oa lev gc kc φ ρ
        (Fin.cases kc (Fin.cases qc (Fin.cases hc (Fin.cases bc
          (Fin.cases xc (Fin.cases ec (Fin.cases fc (fun j => j.elim0)))))))) (by
          intro g gf
          obtain_dep ⟨t,x,ft,hx,app⟩ := ra_fs_append_decomp_l Z bs ((sg g).mp gf)
          have te := (sp t).mpr ft
          obtain_dep ⟨i,ik,ti⟩ := hf.1.2.2 t te
          obtain_dep ⟨a,ak,ia⟩ := pair.label_l ik (sub x hx)
          exact ⟨a,ak,(sat a g).mpr ⟨t,te,x,hx,i,ik,app,ti,ia⟩⟩)
      refine (read _).mpr ⟨F,gc,r,rc,sg,fn0_function_l k fn,?_⟩
      intro g g' a ga ga'
      obtain_dep ⟨t,_,x,_,i,_,app,ti,l⟩ := (sat a g).mp (val g a ga)
      obtain_dep ⟨t',_,x',_,i',_,app',ti',l'⟩ := (sat a g').mp (val g' a ga')
      obtain ⟨rfl,rfl⟩ := pair.label_inj_l l l'
      obtain rfl := hf.2 t t' i ti ti'
      obtain_dep ⟨q,tag⟩ := I.total b x
      exact Z.1.eq_of_same_members g g' fun p => (app.mem_l tag Z.1 p).trans (app'.mem_l tag Z.1 p).symm
  obtain_dep ⟨E,ec,f,fc,space,hf⟩ := (read n).mp (step n nw)
  exact ⟨E,f,ec,fc,space,hf⟩

end YesMetaZFC.SetTheory.InnerModel
