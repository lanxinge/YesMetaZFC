import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportSeed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportGeneration
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPowerReflection

/-! # 任意序数后继在正规种子处的实际求值 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

structure Nm_stage_seed_d (ω κ α β S G q j Y d p l Y' d' k t κ₀ r a : M.Domain) : Prop where
  elementary : Smap_d I ω d d' Y Y' k
  move : ∀ t x y, Nm_stage_value_d q j t x → Nm_stage_value_d p l t y → Rd_entry_d x y k
  critical : Nm_term_d Z ω α G t
  ground : Nm_ground_term_d S κ t
  image : Nm_stage_value_d q j t κ₀
  seed : Nm_term_d Z ω β G r
  value : Nm_stage_value_d p l r a
  point : Nm_point_term_d α r

/-- 任意后继阶段由同一条实际过渡的函数像在新种子处求值生成。
每个函数确实属于整个旧传递模型，定义域等于原临界点在该阶段的像。 -/
theorem nm_stage_successor_generate_l (hZFC : M.Models ZFC)
    {ω κ θ X c R S G U α β D q j Y d K p l Y' d' K' : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oa : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (regular : M.IsRegularCardinal I θ) (rank : V_d I θ X) (κX : M.mem κ X)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (src : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (old : Nm_stage_d Z ω α U G D q j Y d K) (new : Nm_stage_d Z ω β U G D p l Y' d' K') :
    ∃ k t κ₀ r a, Nm_stage_seed_d Z ω κ α β S G q j Y d p l Y' d' k t κ₀ r a ∧
      ∀ y, M.mem y Y' → ∃ f, M.mem f Y ∧ Fn0_d κ₀ Y f ∧ ∃ g, Rd_entry_d f g k ∧ Rd_entry_d a y g := by
  let kp := ZF.modelsKP Z
  have xt := v_transitive_l I rank
  have oβ := KP.successor_isOrdinal kp oa succ
  have sub : M.MemberSubset α β := fun a ha => (succ a).mpr (Or.inl ha)
  have ⟨_,_,_,_,_,_,terms,_,_,quot,_,_,ty,my,bj,_⟩ := old
  have ⟨_,_,_,_,_,_,terms',_,_,quot',_,_,ty',my',bj',_⟩ := new
  obtain ⟨k,ek,move⟩ := nm_stage_map_l Z hw sub old new
  obtain ⟨t,tt,tg⟩ := nm_ground_term_l Z hw (ℓ := α) funs κX
  obtain ⟨b,hb,tb⟩ := quot.projection.function.2.1 t ((terms t).mpr tt)
  obtain ⟨κ₀,_,bκ⟩ := bj.1.1.2.2 b hb
  have tκ : Nm_stage_value_d q j t κ₀ := ⟨b,tb,bκ⟩
  obtain ⟨r,rt,rp⟩ := nm_seed_term_l Z hw hκ wκ oβ succ.predecessor_mem space funs (xt κ κX)
  obtain ⟨b,hb,rb⟩ := quot'.projection.function.2.1 r ((terms' r).mpr rt)
  obtain ⟨a,_,ba⟩ := bj'.1.1.2.2 b hb
  have ra : Nm_stage_value_d p l r a := ⟨b,rb,ba⟩
  refine ⟨k,t,κ₀,r,a,⟨ek,move,tt,tg,tκ,rt,ra,rp⟩,?_⟩
  intro y hy
  obtain ⟨b,hb,by₀⟩ := bj'.2 y hy
  obtain ⟨w,wb⟩ := (quot'.projection.range b).mp hb
  have wv : Nm_stage_value_d p l w y := ⟨b,wb,by₀⟩
  have wt := (terms' w).mp (quot'.projection.function.bound_l wb).1
  obtain ⟨A,B,n,m,e,v,P,Q,f,g,u,aα,hn,hm,bs,be,app,bv,ei,vi,fp,fq,ff,fg,ut,ws,us,fr,gr,cs⟩ :=
    nm_support_sections_l Z hw hκ regular rank κX oa succ space funs wt
  have bβ : M.MemberSubset B β := fun x hx => ((bs x).mp hx).elim
    (fun h => sub x (aα x h)) (fun eq => eq.symm ▸ succ.predecessor_mem)
  have mω : M.mem m ω := by
    obtain ⟨m',hm',hmω⟩ := hw.1.2 n hn
    exact hm'.eq Z.1 hm ▸ hmω
  obtain ⟨V,pow⟩ := nm_power_exists_l Z (n := n) (D := P) (U := U)
  obtain ⟨W,pow'⟩ := nm_power_exists_l Z (n := m) (D := Q) (U := U)
  obtain ⟨G₀,c₀,p₀,C₀,T₀,j₀,f₀,m₀,e₀,s₀,_⟩ := nm_stage_chart_l Z hw hκ wκ oa measure space funs src diag
    old hn be ei aα fp pow
  obtain ⟨G₁,c₁,p₁,C₁,T₁,j₁,f₁,m₁,e₁,s₁,_⟩ := nm_stage_chart_l Z hw hκ wκ oβ measure space funs src diag
    new mω bv vi bβ fq pow'
  obtain ⟨g₀,hg₀,gg₀⟩ := m₀.map.projection.2.2 g ((f₀ g).mpr fg)
  obtain ⟨h,hY,gh⟩ := e₀.1.1.2.2 g₀ hg₀
  have uh := (s₀ u g g₀ h ut us gg₀ gr).mp gh
  obtain ⟨fκ,ffκ,fconst,rκ⟩ := nm_component_ground_rep_l Z space funs tt be fp tg
  obtain ⟨b,_,fκb⟩ := m₀.map.projection.2.2 fκ ((f₀ fκ).mpr ffκ)
  have bκ := (s₀ t fκ b κ₀ tt tg.supports_l fκb rκ).mpr tκ
  have ult := nm_power_ultra_l Z hw hκ wκ measure hn fp pow
  have hf : Fn0_d κ₀ Y h := (nm_power_domain_l Z hZFC hw ult xt src ty my f₀ m₀ e₀ κX fconst fκb gg₀ bκ gh).mpr
    ⟨P,ult.1.2.1,fun s hs => by
      obtain ⟨h,_,sh⟩ := fg.2.2 s hs
      exact ⟨h,sh,((cs s h).mp sh).2.1⟩⟩
  obtain ⟨h',_,hh'⟩ := ek.1.1.2.2 h hY
  have ut' := nm_term_mono_l Z ut sub
  obtain ⟨drop,g',fd,drop_last,cg,us',gu⟩ := nm_component_expand_last_l Z space funs ut' hm be bv
    (fun a ha => (bs a).mpr (Or.inl ha)) bβ app fp fq (fn0_of_function_l kp fg) us gr
  obtain ⟨h₁,_,g'h⟩ := m₁.map.projection.2.2 g' ((f₁ g').mpr (fn0_function_l kp cg.1))
  have ih := (s₁ u g' h₁ h' ut' us' g'h gu).mpr (by
    obtain ⟨b,hb,ub⟩ := quot'.projection.function.2.1 u ((terms' u).mpr ut')
    obtain ⟨z,_,bz⟩ := bj'.1.1.2.2 b hb
    have hz := move u h z uh ⟨b,ub,bz⟩
    exact ek.1.1.1.2 h z h' hz hh' ▸ (show Nm_stage_value_d p l u z from ⟨b,ub,bz⟩))
  obtain ⟨r',fr',sr,lr,rr⟩ := nm_component_last_rep_l Z space funs rt bv fq
    ((app.2 n α).mpr (Or.inr ⟨rfl,rfl⟩)) (fun _ _ ts _ _ ib => rp.support_l ts ib) rp.2.2
  obtain ⟨a₁,_,r'a⟩ := m₁.map.projection.2.2 r' ((f₁ r').mpr fr')
  obtain ⟨y₁,_,fy⟩ := m₁.map.projection.2.2 f ((f₁ f).mpr ff)
  have ia := (s₁ r r' a₁ a rt sr r'a rr).mpr ra
  have iy := (s₁ w f y₁ y wt ws fy fr).mpr wv
  have ult' := nm_power_ultra_l Z hw hκ wκ measure mω fq pow'
  refine ⟨h,hY,hf,h',hh',nm_power_eval_l Z hZFC hw ult' xt src ty' my' f₁ m₁ e₁ r'a fy g'h ia iy ih ?_⟩
  intro z hz
  obtain ⟨s,b,fs,bκ,last⟩ := nm_append_split_l Z hm ((fq z).mp hz)
  have hs := (fp s).mpr fs
  have dz := drop_last z s b hz hs last
  obtain ⟨x,_,zx⟩ := ff.2.2 z hz
  obtain ⟨F,_,sF⟩ := fg.2.2 s hs
  exact ⟨b,x,F,lr z b hz ((last.2 n b).mpr (Or.inr ⟨rfl,rfl⟩)),zx,(cg.value_l fd (fn0_of_function_l kp fg) dz).mpr sF,
    (((cs s F).mp sF).2.2 b x).mpr ⟨bκ,z,last,zx⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
