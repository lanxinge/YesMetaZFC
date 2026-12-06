import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredSeed
import YesMetaZFC.Model.SetTheory.Source.Field
import YesMetaZFC.Model.SetTheory.ReducedPower.Copy

/-! # 吸收种子上的高层超幂分量 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 用返回目标中的种子读出一个完整初等分量。
目标主超幂的每个代表等于种子处的常值，两次初等图复合得到求值图。 -/
theorem ep_seed_component_l {ω c d X R Y S π D D' a P U G b p C T : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (map : Smap_d I ω c d X Y π)
    (theory : Sc_theory_d I ω X R) (collect : Sc_collection_d I ω X R)
    (small : Rf_small_d I X R D) (dd : Rd_entry_d D D' π) (ha : M.mem a D')
    (field : Source_d X D P) (ultra : Rel_ultra_d D P U)
    (seed : ∀ B B', M.mem B P → Rd_entry_d B B' π → (M.mem B U ↔ M.mem a B'))
    (family : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d D X f)
    (source : Rp_model_d I D X U R b G p C T) :
    ∃ e, Smap_d I ω b d C Y e ∧
      ∀ f F B x, Rd_entry_d f F π → Rd_entry_d f B p → Rd_entry_d a x F → Rd_entry_d B x e := by
  have kp := ZF.modelsKP Z
  have dY := map.1.1.output_mem_of_pairMember dd
  have aY := yt D' dY a ha
  have th := theory.map_l I Z hw mx.1 my.1 map
  have cy := Sc_collection_d.map_l I Z hw collect mx.1 my.1 (smem_ext_l I mx.1 mx.2 xt Z.1)
    (smem_ext_l I my.1 my.2 yt Z.1) map
  have sx := collect.uniform_l I small
  have sy := cy.uniform_l I ((map.small_l I Z hw mx.1 my.1 dd).mp small)
  obtain ⟨Q,hQ,q⟩ := sc_source_field_l I Z hw yt my th dY
  let φ : Delta0UnarySchema 1 := {code := .mem 1 0, delta0 := .mem ..}
  obtain ⟨V,hv₀⟩ := KP.separation_exists_d kp φ ⟨fun _ => a,fun _ => a⟩ Q
  have hv B : M.mem B V ↔ M.mem B Q ∧ M.mem a B := hv₀ B
  have v : Rel_ultra_d D' Q V := by
    refine ⟨q,⟨fun B h => q.bounds B ((hv B).mp h).1,(hv D').mpr ⟨q.top,ha⟩,?_⟩,
      fun B h => ((hv B).mp h).1,fun B E hB hE sub => (hv E).mpr ⟨hE,sub a ((hv B).mp hB).2⟩,
      fun B hB => ⟨a,((hv B).mp hB).2⟩,?_⟩
    · intro B E hB hE
      obtain ⟨L,lQ,l⟩ := q.inter B E ((hv B).mp hB).1 ((hv E).mp hE).1
      exact ⟨L,(hv L).mpr ⟨lQ,(l a).mpr ⟨((hv B).mp hB).2,((hv E).mp hE).2⟩⟩,
        fun x hx => ((l x).mp hx).1,fun x hx => ((l x).mp hx).2⟩
    · intro B E hB hE diff
      by_cases h : M.mem a B
      · exact .inl ((hv B).mpr ⟨hB,h⟩)
      · exact .inr ((hv E).mpr ⟨hE,(diff a).mpr ⟨ha,h⟩⟩)
  have read B B' (bP : M.mem B P) (bb : Rd_entry_d B B' π) : M.mem B U ↔ M.mem B' V := by
    have bd := (map.subset_l Z hw xt yt mx my bb dd).mp ((field B).mp bP).2
    exact (seed B B' bP bb).trans ((hv B').trans
      ⟨And.right,fun h => ⟨(hQ B').mpr ⟨map.1.1.output_mem_of_pairMember bb,bd⟩,h⟩⟩).symm
  obtain ⟨H,hH⟩ := rp_family_exists_l kp D' Y Y
  have constant x (hx : M.mem x Y) : ∃ f, M.mem f H ∧ Rs_const_d D' x f := by
    obtain ⟨f,B,hf,hB,ff,fs⟩ := sc_constant_l Z hw yt my th dY hx
    exact ⟨f,(hH f).mpr ⟨hf,ff.mono_target_l (yt B hB)⟩,fun s hs => (fs s x).mpr ⟨hs,rfl⟩⟩
  obtain ⟨z,r,E,W,mod⟩ := rp_model_exists_l I Z v.base (fun f hf => ((hH f).mp hf).2)
    ((constant a aY).imp fun _ h => h.1) S
  obtain ⟨i,ei,ci⟩ := rs_constant_embedding_l Z hw yt my th sy dY hQ v hH mod
  obtain ⟨K,j,hK,ks,ej,lift⟩ := rs_copy_embedding_l Z hw xt yt mx my map theory sx sy dd field hQ ultra v
    read family hH source mod
  obtain ⟨A,aY',as⟩ := (th.algebra_l I kp yt my).pair a a aY aY
  have aA : M.mem a A := (as a).mpr (.inl rfl)
  have aV := (hv A).mpr ⟨(hQ A).mpr ⟨aY',fun s hs => ((as s).mp hs).elim (fun h => h ▸ ha) (fun h => h ▸ ha)⟩,aA⟩
  have value {f B x} (fr : Rd_entry_d f B r) (ax : Rd_entry_d a x f) : Rd_entry_d x B i := by
    have hfun := mod.map.functions f (mod.map.projection.input_mem_of_pairMember fr)
    have hx := (hfun.bound_l ax).2
    obtain ⟨g,hg,gx⟩ := constant x hx
    obtain ⟨B',_,gr⟩ := mod.map.projection.2.2 g hg
    have eq := (rp_kernel_l I Z.1 v.base mod.map fr gr).mpr ⟨A,aV,fun s hs => by
      have es := ((as s).mp hs).elim id id
      subst s
      exact ⟨x,hx,ax,gx a ha⟩⟩
    exact (ci x B).mpr ⟨hx,g,hg,gx,eq.symm ▸ gr⟩
  have onto B (hB : M.mem B E) : ∃ x, M.mem x Y ∧ Rd_entry_d x B i := by
    obtain ⟨f,fr⟩ := (mod.map.range B).mp hB
    obtain ⟨x,hx,ax⟩ := (mod.map.functions f (mod.map.projection.input_mem_of_pairMember fr)).2.1 a ha
    exact ⟨x,hx,value fr ax⟩
  obtain ⟨k,bj,inv⟩ := ZF.exists_inverseBijectionWithPairs Z I ⟨ei.1,onto⟩
  have ek : Smap_d I ω z d E Y k := smap_of_iso_l I Z hw mod.code my.1 bj
    (fun x y a b xa yb => (ei.relation_l I Z hw my.1 mod.code ((inv x a).mp xa) ((inv y b).mp yb)).symm)
  obtain ⟨e,elem,comp⟩ := smap_comp_l I Z ej ek
  refine ⟨e,elem,fun f F B x ff fB ax => ?_⟩
  have fK := (ks f F).mpr ⟨source.map.projection.input_mem_of_pairMember fB,ff⟩
  obtain ⟨B',_,fr⟩ := mod.map.projection.2.2 F (hK.output_mem_of_pairMember fK)
  exact (comp B x).mpr ⟨source.map.projection.output_mem_of_pairMember fB,B',lift f F B B' fK fB fr,
    (inv B' x).mpr (value fr ax)⟩

end YesMetaZFC.SetTheory.LargeCardinal
