import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredCopy
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredExtender
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RankAgreement

/-! # 活动吸收边的高低返回图逐点一致 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 高层从同一扩展器和低层返回图构造。原超幂唯一性识别低秩段，
再用实际代表的求值等式识别返回图在整个低层上的限制。 -/
theorem It_ultra_d.high_cut_return_l
    {ω κ K L X R F c d j N S k P R₀ c₀ π η σ e Y W V W₀ v K₀ : M.Domain}
    (low : It_ultra_d I ω κ L F c d j) (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d I ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L)
    (high : Ep_source_d I ω κ K₀ P R₀) (mp : Smem_d I c₀ P R₀)
    (xP : M.mem X P) (rank : Vr_d P k X) (hk : M.IsLimitOrdinal k) (regular : Sc_regular_d P k)
    (my : Smem_d I e Y W) (yt : M.TransitiveSet Y) (map : Smap_d I ω c₀ e P Y σ)
    (mv : Smem_d I v V W₀) (vt : M.TransitiveSet V) (ret : Smap_d I ω d v N V η)
    (comp : It_comp_d j η π) (cut : M.IsRestrictionOf I π σ X) :
    ∃ l U S₀ i τ k₁, Smem_d I l U S₀ ∧ M.TransitiveSet U ∧ It_ultra_d I ω κ L F c₀ l i ∧
      Smap_d I ω l e U Y τ ∧ It_comp_d i τ σ ∧
      Rd_entry_d k k₁ i ∧ M.mem N U ∧ Vr_d U k₁ N ∧ Sc_regular_d U k₁ ∧
      M.IsRestrictionOf I j i X ∧ M.IsRestrictionOf I η τ N ∧
      (∀ y, (∃ x, Rd_entry_d x y τ) ↔ Nm_seed_image_d ω κ L P σ η y) := by
  obtain_dep ⟨l,U,S₀,i,τ,mu,ut,up,tau,square,seeds,image⟩ := low.high_return_l hZFC source mx mn
    family coherent atoms normal hκ hL high mp xP rank hk my yt map mv vt ret comp cut
  have agree : Ea_agree_d ω κ X P := fun n D B hn hd sub =>
    high.rank_agree_l Z xP rank hk source.cardinal_mem n D B hn hd sub
  have fam := family.transfer_l agree
  obtain_dep ⟨_,_,b,R₁,k₁,N₁,c₁,S₁,i₁,small,ms,kU,ki,nU,level,reg,mm,old,lower,_⟩ :=
    it_ultra_rank_l hZFC high fam (coherent.transfer_l Z agree) mp mu up xP rank regular source.cardinal_mem hκ
  obtain_dep ⟨eq,er⟩ := smem_unique_l I Z.1 ms mx
  subst b R₁
  obtain_dep ⟨eq,ed,ei⟩ := it_ultra_unique_l Z source family mx mm mn old low
  subst N₁ c₁ i₁
  have nt := low.transitive_l Z mn.1
  have move : ∀ x y, Rd_entry_d x y η → Rd_entry_d x y τ := by
    intro x y xy
    obtain_dep ⟨X₀,R₀,N₀,S₀,J,O,W,A,p,T,B,q,z,C,E,h,g,
      mx₀,mn₀,system,limit,model,wc,bj,eg,eh,const,jj,compose⟩ := low
    obtain_dep ⟨ex,er⟩ := smdl_unique_l I mx₀.1 mx.1
    obtain_dep ⟨en,es⟩ := smdl_unique_l I mn₀.1 mn.1
    subst X₀ R₀ N₀ S₀
    have hx := ret.1.1.input_mem_of_pairMember xy
    obtain_dep ⟨H,hH,Hx⟩ := bj.2 x hx
    obtain_dep ⟨n,a,D,f,hn,haJ,ha,hD,hf,fn,rep⟩ := ep_repr_surjective_l Z family system limit hH
    have ei : Ei_d ω L a := (system.indices a).mp haJ
    obtain_dep ⟨f₀,fN,ff⟩ := jj.1.1.2.2 f hf
    have fixed := (ep_seed_collapse_l Z source hκ.transitive hL.transitive family coherent atoms normal
      system limit wc (fn0_of_function_l (ZF.modelsKP Z) bj.1.1)).2
    have ax := ep_value_apply_l hZFC source family coherent system limit model nt mn eg fixed const compose ff
      (show Ep_value_d q g a f x from ⟨H,rep,Hx⟩)
    have aN := (rd_entry_transitive_l nt fN ax).1
    obtain_dep ⟨a',_,aa⟩ := ret.1.1.2.2 a aN
    obtain_dep ⟨f',_,fv⟩ := ret.1.1.2.2 f₀ fN
    have entry := (ret.entry_l Z source.omega nt vt mn mv aa xy fv).mp ax
    have fσ := ((cut.2 f f').mp ((comp.2 f f').mpr ⟨f₀,ff,fv⟩)).2
    obtain_dep ⟨z,z₀,z'⟩ := (square.2 f f').mp fσ
    have ez := (up.elementary_l Z mp.1 mu.1).1.1.1.2 f z f₀ z₀ ((lower.2 f f₀).mp ff).2
    have ff' : Rd_entry_d f₀ f' τ := ez ▸ z'
    obtain_dep ⟨y',_,yy⟩ := tau.1.1.2.2 x (ut N nU x hx)
    have entry' := (tau.entry_l Z source.omega ut yt mu my (seeds a a' ei aa) yy ff').mp ax
    obtain_dep ⟨_,B,bP,fb⟩ := high.function_l Z (high.transitive X xP f hf)
      (fn.mono_target_l (high.transitive X xP))
    obtain_dep ⟨B',_,bb⟩ := map.1.1.2.2 B bP
    obtain_dep ⟨D',_,dd⟩ := map.1.1.2.2 D (high.space_mem_l Z hn hD)
    have fn' := (map.function_l Z source.omega high.transitive yt mp my dd bb fσ).mp fb
    have eq := (fn0_function_l (ZF.modelsKP Z) fn').1.2 a' y' y entry' entry
    exact eq ▸ yy
  have restriction : M.IsRestrictionOf I η τ N := by
    refine ⟨ret.1.1.1.1,fun x y => ⟨fun xy => ⟨ret.1.1.input_mem_of_pairMember xy,move x y xy⟩,?_⟩⟩
    rintro ⟨hx,xy⟩
    obtain_dep ⟨y',_,xy'⟩ := ret.1.1.2.2 x hx
    exact tau.1.1.1.2 x y' y (move x y' xy') xy ▸ xy'
  exact_pack ⟨l,U,S₀,i,τ,k₁,mu,ut,up,tau,square,ki,nU,level,reg,lower,restriction,image⟩

/-- 吸收所用的同一扩展器还搬运高层正规测度。低秩段及其返回图原样
进入后继，作为下一条活动边的输入。 -/
theorem It_ultra_d.measured_return_l
    {ω κ K L X R F c d j N S P R₀ c₀ π η σ e Y W V W₀ v K₀ κ₀ m₀ : M.Domain}
    (low : It_ultra_d I ω κ L F c d j) (source : Ep_source_d I ω κ K X R)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d I ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (hκ : M.IsOrdinal κ) (hL : M.IsOrdinal L)
    (high : Ep_source_d I ω κ K₀ P R₀) (mp : Smem_d I c₀ P R₀)
    (k u : (smdl_structure_l I (R := R₀) mp.1.2.1).Domain) (measure : Nm_measure_d k u)
    (xP : M.mem X P) (rank : Vr_d P k.val X)
    (my : Smem_d I e Y W) (yt : M.TransitiveSet Y) (map : Smap_d I ω c₀ e P Y σ)
    (kk : Rd_entry_d k.val κ₀ σ) (uu : Rd_entry_d u.val m₀ σ) (reg : M.IsRegularCardinal I κ₀)
    (mv : Smem_d I v V W₀) (vt : M.TransitiveSet V) (ret : Smap_d I ω d v N V η)
    (comp : It_comp_d j η π) (cut : M.IsRestrictionOf I π σ X) :
    ∃ l U S₀ i τ, ∃ mu : Smem_d I l U S₀, M.TransitiveSet U ∧
      It_ultra_d I ω κ L F c₀ l i ∧ Smap_d I ω l e U Y τ ∧ It_comp_d i τ σ ∧
      M.mem N U ∧ M.IsRestrictionOf I j i X ∧ M.IsRestrictionOf I η τ N ∧
      (∀ y, (∃ x, Rd_entry_d x y τ) ↔ Nm_seed_image_d ω κ L P σ η y) ∧
    ∃ k₁ u₁ : (smdl_structure_l I (R := S₀) mu.1.2.1).Domain,
      Rd_entry_d k.val k₁.val i ∧ Rd_entry_d u.val u₁.val i ∧ Rd_entry_d k₁.val κ₀ τ ∧ Rd_entry_d u₁.val m₀ τ ∧
      Vr_d U k₁.val N ∧ Sc_regular_d U k₁.val ∧ Nm_measure_d k₁ u₁ := by
  have hw := source.omega
  have rk := (map.regular_l Z hw high.transitive yt mp my kk).mpr (sc_regular_l Z reg Y)
  have hk := (map.limit_l Z hw high.transitive yt mp my kk).mpr reg.isLimitOrdinal
  obtain_dep ⟨l,U,S₀,i,τ,K,mu,ut,ultra,back,square,ki,nU,vr,rg,small,restriction,image⟩ :=
    low.high_cut_return_l hZFC source mx mn family coherent atoms normal hκ hL
      high mp xP rank hk rk my yt map mv vt ret comp cut
  have hi := ultra.elementary_l Z mp.1 mu.1
  obtain_dep ⟨V,vU,ui⟩ := hi.1.1.2.2 u.val u.property
  let k₁ : (smdl_structure_l I (R := S₀) mu.1.2.1).Domain := ⟨K,hi.1.1.output_mem_of_pairMember ki⟩
  let u₁ : (smdl_structure_l I (R := S₀) mu.1.2.1).Domain := ⟨V,vU⟩
  obtain_dep ⟨a,ka,ak⟩ := (square.2 _ _).mp kk
  obtain_dep ⟨b,ub,bu⟩ := (square.2 _ _).mp uu
  have eₖ := hi.1.1.1.2 _ _ _ ka ki
  have eᵤ := hi.1.1.1.2 _ _ _ ub ui
  exact_pack ⟨l,U,S₀,i,τ,mu,ut,ultra,back,square,nU,small,restriction,image,k₁,u₁,ki,ui,(show Rd_entry_d K κ₀ τ from eₖ ▸ ak),(show Rd_entry_d V m₀ τ from eᵤ ▸ bu),vr,rg,
    (nm_measure_map_l Z hw high.transitive ut mp mu hi (k' := k₁) (u' := u₁) ki ui).mp measure⟩

end YesMetaZFC.SetTheory.LargeCardinal
