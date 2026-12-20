import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePullChoice

/-! # 程序在生成壳的传递坍塌中重现

在原操作表的行上作内部归纳。测度判定沿坍塌列回读，普通的最小选值
只用壳的闭性和子程序的逐点交换。等级无需是外部标准自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Dj_pulled_d / dj_pulled_m (j n Q m F) in M using e :=
  ⟪(m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m,n)) →
    ∃ G, rd_entry0_sat_l(m,G,Q) ∧ Ra_comm_d(j,G,F)⟫

namespace Dj_reduced_m
variable {ω η B d X U θ T V W Y P n m l F G H F₀ G₀ H₀ U₀ Y₀ P₀ : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

private theoremₛ coord_l {left} (src : Ra_coord_graph_d left W F)
    (dst : Ra_coord_graph_d left r.R F₀) : Ra_comm_d r.e F₀ F := by
  intro x a y b xa xy ab
  obtain_dep ⟨_,_,_,_,s,t,f⟩ := r.embedding
  have map := f.s0_l I
  have tr := r.trans_l Z
  have tw := (h.t.base_l Z).trans
  obtain_dep ⟨v,_,yv⟩ := f.inject.1.2.2 y (dst.1.bound_l xy).2
  suffices v = b from this ▸ yv
  apply Ra_coord_d.unique_l _ (src.2 _ _ ab)
  rcases dst.2 _ _ xy with ⟨z,zr,pair⟩ | ⟨bad,rfl⟩
  · obtain_dep ⟨w,ww,zw⟩ := f.inject.1.2.2 z zr
    refine .inl ⟨w,ww,?_⟩
    cases left
    · exact (map.kpair_l k s t tr tw zw yv xa).mp pair
    · exact (map.kpair_l k s t tr tw yv zw xa).mp pair
  · refine .inr ⟨?_,f.inject.1.1.2 _ _ _ yv xa⟩
    rintro ⟨_,_,tag⟩
    obtain_dep ⟨_,_,_,_,pair⟩ := map.kpair_preimage_l k s t tr tw xa tag
    exact bad ⟨_,_,pair⟩

private theoremₛ zip_l (fn : Fn0_d r.R r.R F₀) (gn : Fn0_d r.R r.R G₀)
    (left : Ra_comm_d r.e F₀ F) (right : Ra_comm_d r.e G₀ G)
    (src : Ra_zip_d W F G H) (dst : ∀ ⦃x a b p⦄, Rd_entry_d x a F₀ → Rd_entry_d x b G₀ →
      KPair_d M p a b → Rd_entry_d x p H₀) (hn : Fn0_d r.R r.R H₀) : Ra_comm_d r.e H₀ H := by
  intro x y p q xy xp yq
  obtain_dep ⟨a,_,b,_,ya,yb,ab⟩ := src.2 _ _ yq
  obtain_dep ⟨u,ur,xu⟩ := fn.2.1 x (hn.bound_l xp).1
  obtain_dep ⟨v,vr,xv⟩ := gn.2.1 x (hn.bound_l xp).1
  obtain_dep ⟨t,_,uv⟩ := (ja_value_closed_l K r.index r.layer).1.pair_l k ur vr
  obtain rfl := (fn0_function_l k hn).1.2 _ _ _ (dst xu xv uv) xp
  obtain_dep ⟨s,_,ps⟩ := (r.delta_l Z).inject.1.2.2 t (hn.bound_l xp).2
  have tag : KPair_d M s a b := by
    transferₛ from uv via (r.delta_l Z).delta using [ps,left _ _ _ _ xy xu ya,right _ _ _ _ xy xv yb,kpair0_delta_l]
      reading kpair0_sat_l
  exact kpair_unique_l M Z.1 tag ab ▸ ps

variable (u : Ra_measured_m k ω r.β U₀ r.R Y₀ P₀) (eq : u.V = r.D)
  (tail : Dj_tail_read_d l r.c r.β U₀ Y₀)
include u eq tail

theoremₛ pull_l (mf : Rd_entry_d m F P) (le : M.mem m n ∨ m = n) :
    ∃ G, Rd_entry_d m G P₀ ∧ Ra_comm_d r.e G F := by
  let e := r.e
  let t := h.t
  let D := Dj_pulled_d e n P₀
  suffices D m F from this le
  apply t.ops.induction_l D ?_ ?_ mf
  · obtainₛ Q,_rel,read := ⟪i,f ∈ Y | rd_entry0_sat_l(i,f,P) ∧ Dj_pulled_d(e,n,P₀,i,f)⟫ using I
    refine ⟨Q,fun i f => (read i f).trans ⟨fun v => v.2.2,fun v => ?_⟩⟩
    obtain ⟨iw,fy,_⟩ := t.ops.bound_l v.1
    exact ⟨(ja_step_spec_l K t.step).2.1 _ ((t.base_l Z).trans _ t.index _ iw),fy,v⟩
  intro Q read i f row rule low
  have iw := (t.ops.bound_l row).1
  have prev {j} (ji : M.mem j i) : M.mem j n :=
    low.elim (fun lt => (t.omega.members_areOrdinals k n h.degree).transitive i lt j ji)
      (fun h => h ▸ ji)
  rcases rule with rfl | id | left | right | ⟨A,_,a,op⟩ | ⟨j,ji,old⟩
  · exact ⟨u.H,u.eval_l Z iw,r.evaluator_l Z u eq⟩
  · obtain_dep ⟨G,ig,defG⟩ := u.identity_l Z iw
    refine ⟨G,ig,?_⟩
    intro x y z w xy xz yw
    have fn := fn0_function_l k (u.bound_l Z ig)
    obtain rfl := fn.1.2 x x z (defG _ (fn.input_mem_of_pairMember xz)) xz
    exact (fn0_function_l k id.1).1.2 y y w (id.2 _ (id.1.bound_l yw).1) yw ▸ xy
  · obtain_dep ⟨G,ig,defG⟩ := u.coord_l Z iw true
    exact ⟨G,ig,r.coord_l Z left defG⟩
  · obtain_dep ⟨G,ig,defG⟩ := u.coord_l Z iw false
    exact ⟨G,ig,r.coord_l Z right defG⟩
  · obtain ⟨ia,good⟩ := (read i A).mp a
    obtain_dep ⟨A',ia',first⟩ := good low
    rcases op with q | ret | ⟨B,_,bb,op⟩
    · obtain_dep ⟨G,ig,q'⟩ := u.quant_l Z ia'
      exact ⟨G,ig,r.quant_l Z u tail ia row low ia' first q q'⟩
    · obtain_dep ⟨G,ig,ret'⟩ := u.return_l Z ia'
      exact ⟨G,ig,r.return_l Z u tail ia row low ia' first ret ret'⟩
    obtain ⟨ib,good'⟩ := (read i B).mp bb
    obtain_dep ⟨B',ib',second⟩ := good' low
    have fn := u.bound_l Z ia'
    have gn := u.bound_l Z ib'
    rcases op with zip | comp
    · obtain_dep ⟨G,ig,zip'⟩ := u.zip_l Z ia' ib'
      exact ⟨G,ig,r.zip_l Z fn gn first second zip zip' (u.bound_l Z ig)⟩
    · obtain_dep ⟨G,ig,comp'⟩ := u.comp_l Z ia' ib'
      refine ⟨G,ig,?_⟩
      intro x y z w xy xz yw
      obtain_dep ⟨a,ya,aw⟩ := (comp.entry_l (t.bound_l Z ia) (t.bound_l Z ib)).mp yw
      obtain_dep ⟨b,br,xb⟩ := fn.2.1 x ((u.bound_l Z ig).bound_l xz).1
      obtain_dep ⟨c,_,bc⟩ := gn.2.1 b br
      exact (fn0_function_l k (u.bound_l Z ig)).1.2 _ _ _ (comp' xb bc) xz ▸
        second b a c w (first x y b a xy xb ya) bc aw
  · rcases old with lift | ⟨A,_,a,min⟩
    · obtain_dep ⟨G,jg,comm⟩ := ((read j f).mp lift).2 (.inl (prev ji))
      exact ⟨G,u.ops.lift_l jg iw ji,comm⟩
    · obtain ⟨ja,good⟩ := (read j A).mp a
      obtain_dep ⟨A',ja',same⟩ := good (.inl (prev ji))
      obtain_dep ⟨G,ig,min'⟩ := u.minimum_l Z ja' iw ji
      exact ⟨G,ig,r.minimum_l Z u eq row low (t.bound_l Z ja) (u.bound_l Z ja') same min min'⟩

end Dj_reduced_m
end YesMetaZFC.SetTheory.InnerModel
