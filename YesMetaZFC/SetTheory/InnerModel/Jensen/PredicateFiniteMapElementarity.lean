import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation
import YesMetaZFC.SetTheory.InnerModel.Separation.LocalParameters
import YesMetaZFC.Model.SetTheory.ProjectTarski

/-! # 有限检查推出有界初等性

复制图的值域对有限基封闭。在配对的传递界内，带值域参数的定义集也在值域。
非空定义集可以拉回取成员，再沿原图推出 Tarski–Vaught 的见证条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 传递界上的全部原公式可以用同一张图比较。 -/
theoremₛ Ra_fin_map_d.local_l (k : M.Models KP) {X A Y B j U V}
    (h : Ra_fin_map_d k X A Y B j) (cl : Rd_closed_d X) (tx : M.TransitiveSet X)
    (uv : Rd_entry_d U V j) (tu : M.TransitiveSet U)
    (a : {x // M.mem x U}) (b : {x // M.mem x V}) (ab : Rd_entry_d a.val b.val j)
    {n} (p : Formula 1 n) (cp : p.FreeClosed) (ρ : Env (rt_model_l U ⟨a⟩) n)
    (η : Env (rt_model_l V ⟨b⟩) n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  let X₀ := rt_model_l U ⟨a⟩
  let Y₀ := rt_model_l V ⟨b⟩
  let E (x : X₀.Domain) (y : Y₀.Domain) := Rd_entry_d x.val y.val j
  have uX := h.inject.1.input_mem_of_pairMember uv
  obtain_dep ⟨D,dr⟩ := rd_fun_exists_l k .range j j j
  have ran t : M.mem t D ↔ ∃ s, Rd_entry_d s t j := dr t
  have closed : Rd_closed_d D := by
    intro r x y z dx dy dz w dw
    obtain_dep ⟨x₀,xx⟩ := (ran x).mp dx
    obtain_dep ⟨y₀,yy⟩ := (ran y).mp dy
    obtain_dep ⟨z₀,zz⟩ := (ran z).mp dz
    obtain_dep ⟨w₀,wX,src⟩ := cl.exists_l k r (h.inject.1.input_mem_of_pairMember xx)
      (h.inject.1.input_mem_of_pairMember yy) (h.inject.1.input_mem_of_pairMember zz)
    obtain_dep ⟨w',_,ww⟩ := h.inject.1.2.2 w₀ wX
    exact (ran w).mpr ⟨w₀,rd_fun_unique_l k.1 (h.rud r xx yy zz ww src) dw ▸ ww⟩
  have nonempty {x y} (xy : Rd_entry_d x y j) (hy : ∃ z, M.mem z y) : ∃ z, M.mem z x := by
    apply Classical.byContradiction
    intro hx
    have empty : Rd_fun_d .diff x x x x := fun z => iff_of_false (fun hz => hx ⟨z,hz⟩) (fun e => e.2 e.1)
    obtain ⟨z,hz⟩ := hy
    exact ((h.rud .diff xy xy xy xy empty z).mp hz).2 hz
  apply pc_tarski_l E ?_ ?_ ?_ p cp ρ η par
  · intro x
    obtain_dep ⟨y,_,xy⟩ := h.inject.1.2.2 x.val (tx U uX x.val x.property)
    exact ⟨⟨y,(h.member xy uv).mp x.property⟩,xy⟩
  · intro _ _ _ _ xx yy
    exact h.member xx yy
  · intro m φ ξ θ pairs ex
    obtain_dep ⟨T,tD,read⟩ := rt_definable_params_l k closed ((ran V).mpr ⟨U,uv⟩) (h.transitive uv tu)
      b ((ran b.val).mpr ⟨a.val,ab⟩) φ θ (fun i => (ran (θ.bound i).val).mpr ⟨(ξ.bound i).val,pairs i⟩)
    obtain_dep ⟨W,wt⟩ := (ran T).mp tD
    obtain_dep ⟨y,sat⟩ := ex
    obtain_dep ⟨s,sw⟩ := nonempty wt ⟨y.val,(read y.val).mpr ⟨y.property,sat⟩⟩
    obtain_dep ⟨t,_,st⟩ := h.inject.1.2.2 s (tx W (h.inject.1.input_mem_of_pairMember wt) s sw)
    obtain_dep ⟨tV,ht⟩ := (read t).mp ((h.member st wt).mp sw)
    exact ⟨⟨s,(h.member st uv).mpr tV⟩,⟨t,tV⟩,st,ht⟩

theoremₛ Ra_level_d.closed_l (K : M.Models KPi) {A X : M.Domain} (lev : Ra_level_d A X) : Ra_closed_d A X := by
  balance [ja_value_closed_l] via [lev]

/-- 对可截取的扩张，有限检查给出扩张语言的有界初等性。 -/
theoremₛ Ra_fin_map_d.s0_l (Z : M.Models ZF) {c R d S X A Y B j L}
    (h : Ra_fin_map_d (ZF.modelsKP Z) X A Y B j) (lx : Ra_level_d L X)
    (cl : Ra_closed_d A X) (ty : M.TransitiveSet Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S) :
    Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1 := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨_,_,hX⟩ := lx
  have tx := ja_value_trans_l K hX
  refine ⟨h.inject,?_⟩
  intro n p cp dp ρ η par
  -- 先共同界定自由参数，再把该界上的谓词迹作为一个额外参数。
  obtain_dep ⟨x,hx⟩ := sx.1.2.1
  obtain_dep ⟨L,lX,tl,xL⟩ := ja_transitive_enclosure_l Z hX hx
  let v i := (ρ.bound i).val
  obtain_dep ⟨U,uX,tu,lU,all⟩ := rd_finite_enclosed_l k cl.1 lX tl (List.ofFn v) fun a aL => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp aL
    exact ja_transitive_enclosure_l Z hX (ρ.bound i).property
  have ρU i := all (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain_dep ⟨V,_,uv⟩ := h.inject.1.2.2 U uX
  have tv := h.transitive uv tu
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k A U
  have pX := cl.2 U uX P cut
  obtain_dep ⟨Q,_,pq⟩ := h.inject.1.2.2 P pX
  have pred := h.cut uv pq cut
  have inside x (hx : M.mem x U) : M.mem x A ↔ M.mem x P :=
    (((ra_cut_iff_l.mp cut) x).trans (and_iff_right hx)).symm
  have inside' y (hy : M.mem y V) : M.mem y B ↔ M.mem y Q :=
    (((ra_cut_iff_l.mp pred) y).trans (and_iff_right hy)).symm
  obtain_dep ⟨φ,dφ,cφ,read⟩ := pr_trace_delta_l I dp cp (m := n+1) Fin.succ .newest rfl
  let ρ' : Env M (n+1) := ⟨Fin.cases P v,fun _ => P⟩
  let η' : Env M (n+1) := ⟨Fin.cases Q (fun i => (η.bound i).val),fun _ => Q⟩
  have left := read k sx tx tu ρ ρ' (fun i => ⟨rfl,ρU i⟩) inside
  have right := read k sy ty tv η η' (fun i => ⟨rfl,(h.member (par i) uv).mp (ρU i)⟩) inside'
  obtain_dep ⟨C,cX,tc,uC,pC⟩ := rd_bounded_enclosed_l k cl.1 uX tu pX
    (fun z hz => ((ra_cut_iff_l.mp cut z).mp hz).1)
  obtain_dep ⟨D,_,cd⟩ := h.inject.1.2.2 C cX
  have td := h.transitive cd tc
  have qD := (h.member pq cd).mp pC
  have par' : ∀ i, Rd_entry_d (ρ'.bound i) (η'.bound i) j := Fin.cases pq par
  have ξC : ∀ i, M.mem (ρ'.bound i) C := Fin.cases pC (fun i => uC _ (ρU i))
  let ξ : Env (rt_model_l C ⟨⟨P,pC⟩⟩) (n+1) := ⟨fun i => ⟨ρ'.bound i,ξC i⟩,fun _ => ⟨P,pC⟩⟩
  let θ : Env (rt_model_l D ⟨⟨Q,qD⟩⟩) (n+1) :=
    ⟨fun i => ⟨η'.bound i,(h.member (par' i) cd).mp (ξC i)⟩,fun _ => ⟨Q,qD⟩⟩
  have pure := (rt_model_delta_l tc _ dφ ξ).symm.trans
    ((h.local_l k cl.1 tx cd tc ⟨P,pC⟩ ⟨Q,qD⟩ pq φ cφ ξ θ par').trans (rt_model_delta_l td _ dφ θ))
  exact left.trans (pure.trans right.symm)

end YesMetaZFC.SetTheory.InnerModel
