import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportStage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportIteration

section _merged_0_NormalSupportSeedTable
/-! # 同一有限支撑末商中的序数种子列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_seed_at_d / nm_seed_at_m (ω ℓ G q f i x) in M using Z :=
  ⟪∃ t, Nm_term_d(ω,ℓ,G,t) ∧ Nm_point_term_d(i,t) ∧ Nm_stage_value_d(q,f,t,x)⟫

/-- 用唯一值替代把所有正规种子放在同一个末商中。每条读数与该坐标的原项投影相同。 -/
theorem nm_seed_table_l {ω κ ℓ U S G X D A Q E q C T f Y : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (ol : M.IsOrdinal ℓ)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (κX : M.MemberSubset κ X)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) (top : M.mem κ U)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A ∧ M.mem u A ∧ Nm_cmp_d Z U D t u)
    (quot : Nm_quotient_d Z A Q E q C T) (fn : M.IsSetFunctionFromTo I f C Y)
    (rel : ∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b T ↔ M.mem x y)) :
    ∃ F, M.IsSetFunctionFromTo I F ℓ Y ∧
      (∀ i x, Rd_entry_d i x F ↔ M.mem i ℓ ∧ Nm_seed_at_d Z ω ℓ G q f i x) ∧
      ∀ i j x y, M.mem i j → Rd_entry_d i x F → Rd_entry_d j y F → M.mem x y := by
  let ρ : Env M 5 := ⟨fun i => [ω,ℓ,G,q,f].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    code := closedₛ (nm_seed_at_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have sat i x : φ.denote ρ i x ↔ Nm_seed_at_d Z ω ℓ G q f i x := readₛ nm_seed_at_sat_l Z Z.1 ..
  obtain_dep ⟨F,hF,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ℓ) (target := Y) (by
    intro i hi
    obtain_dep ⟨t,tt,ht⟩ := nm_seed_term_l Z hw oκ wκ ol hi space funs κX
    obtain_dep ⟨a,ha,ta⟩ := quot.projection.function.2.1 t ((terms t).mpr tt)
    obtain_dep ⟨b,_,ab⟩ := fn.2.2 a ha
    exact ⟨b,(sat i b).mpr ⟨t,tt,ht,a,ta,ab⟩⟩)
    (fun i _ x y hx hy => by
      obtain_dep ⟨t,tt,ht,a,ta,ax⟩ := (sat i x).mp hx
      obtain_dep ⟨u,ut,hu,b,ub,by₀⟩ := (sat i y).mp hy
      have tu := (eqv t u).mpr ⟨(terms t).mpr tt,(terms u).mpr ut,nm_point_compare_l Z funs diag top tt ht hu⟩
      have ab := (quot.projection.kernel_l Z.1 quot.equal ta ub).mpr tu
      exact fn.1.2 a x y ax (ab.symm ▸ by₀))
    (fun i x _ ix => by
      obtain_dep ⟨_,_,_,_,_,ax⟩ := (sat i x).mp ix
      exact fn.output_mem_of_pairMember ax)
  have graph i x := (read i x).trans (and_congr_right fun _ => sat i x)
  refine ⟨F,hF,graph,?_⟩
  intro i j x y ij ix jy
  obtain_dep ⟨_,t,tt,ht,a,ta,ax⟩ := (graph i x).mp ix
  obtain_dep ⟨_,u,ut,hu,b,ub,by₀⟩ := (graph j y).mp jy
  obtain_dep ⟨h,s,k,ts,ki⟩ := ht.1
  obtain_dep ⟨h',s',l,us,lj⟩ := hu.1
  have tu : Nm_edge_d Z κ t u := ⟨h,s,h',s',ts,us,fun p pp sc uc m n tm un => by
    obtain_dep ⟨v,iv⟩ := sc k i ki
    obtain_dep ⟨w,jw⟩ := uc l j lj
    exact (ht.2.2 p v m iv tm).symm ▸ (hu.2.2 p w n jw un).symm ▸ pp.2 i j v w ij iv jw⟩
  exact (rel a b x y ax by₀).mp ((quot.membership t u a b ta ub).mpr
    ((edge t u).mpr ⟨(terms t).mpr tt,(terms u).mpr ut,κ,top,tu⟩))

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_NormalSupportSeedTable

section _merged_1_NormalSupportOrdinalChart
/-! # 传递阶段在原带标签的序数图中的位置 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Nm_ord_chart_d (ω i U G D B p V e q d Y K s l h : M.Domain) : Prop where
  model : Nm_stage_d Z ω i U G D s l Y d K
  node : ∃ c X R, Di_stage_d I B p V i c X R ∧ M.IsSetBijectionFromTo I h Y X ∧ Smap_d I ω d c Y X h
  term : ∀ t x b, Nm_stage_value_d s l t x → Rd_entry_d x b h → ∃ a, Rd_entry_d t a q ∧ Rd_entry_d b a e

/-- 原序数图的每个节点都由规范传递阶段实现。比较图在末商上保留同一原项。 -/
theorem nm_ord_chart_l (hZFC : M.Models ZFC)
    {ω κ i ℓ U S G X c R D A Q E q C T L B p F V e d₀ X₀ K₀ : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hi : M.mem i ℓ) (ol : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (xt : M.TransitiveSet X) (source : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u Q ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (eqv : ∀ t u, Rd_entry_d t u E ↔ M.mem t A ∧ M.mem u A ∧ Nm_cmp_d Z U D t u)
    (quot : Nm_quotient_d Z A Q E q C T) (sys : Di_system_d ℓ L B p F V)
    (limit : Di_limit_d B p F V e C T)
    (row : ∀ i x, (∃ b, Rd_entry_d b i p ∧ Rd_entry_d b x e) ↔ M.mem i ℓ ∧ Nm_prefix_d Z ω G q i x)
    (stage : Di_stage_d I B p V i d₀ X₀ K₀) :
    ∃ d Y K s l h, Nm_ord_chart_d Z ω i U G D B p V e q d Y K s l h ∧
      M.IsSetBijectionFromTo I h Y X₀ ∧ Smap_d I ω d d₀ Y X₀ h := by
  let kp := ZF.modelsKP Z
  have sub := ol.transitive i hi
  obtain_dep ⟨s,l,Y,d,K,model⟩ := nm_stage_realize_l Z hZFC hw hκ wκ (ol.mem hi) sub
    measure space funs xt source diag terms edge quot
  have ⟨A₁,Q₁,E₁,C₁,T₁,c₁,t₁,r₁,e₁,q₁,m₁,_,_,my,bj,el⟩ := model
  obtain_dep ⟨j,inj,send,_,fwd,bwd,ran⟩ := nm_prefix_transport_l Z sub t₁ terms r₁ edge e₁ eqv q₁ quot
  have atom a b x y (ax : Rd_entry_d a x j) (by₀ : Rd_entry_d b y j) :=
    Iff.intro (fun ab => fwd a b ab x y ax by₀) (bwd a b x y ax by₀)
  obtain_dep ⟨k,bk,ek,move⟩ := nm_stage_iso_l Z hw sys limit stage m₁ inj atom
    (fun x => (ran x).trans ((and_iff_right hi).symm.trans (row i x).symm))
  obtain_dep ⟨inv,bi,ci⟩ := ZF.exists_inverseBijectionWithPairs Z I bj
  have ei := smap_of_iso_l I Z hw my.1 m₁ bi (fun a b x y ax by₀ =>
    (el.relation_l I Z hw m₁ my.1 ((ci a x).mp ax) ((ci b y).mp by₀)).symm)
  obtain_dep ⟨h,fh,ch⟩ := ZF.exists_compositionFunction Z I bi.1.1 bk.1.1
  have bh : M.IsSetBijectionFromTo I h Y X₀ :=
    ⟨⟨fh,fun a b x ax bx => by
      obtain_dep ⟨_,u,au,ux⟩ := (ch a x).mp ax
      obtain_dep ⟨_,v,bv,vx⟩ := (ch b x).mp bx
      exact bi.1.2 a b u au ((bk.1.2 u v x ux vx).symm ▸ bv)⟩,fun b hb => by
      obtain_dep ⟨x,hx,xb⟩ := bk.2 b hb
      obtain_dep ⟨a,ha,ax⟩ := bi.2 x hx
      exact ⟨a,ha,(ch a b).mpr ⟨ha,x,ax,xb⟩⟩⟩
  have eh := smap_of_iso_l I Z hw my.1 stage.1 bh (fun a b x y ax by₀ => by
    obtain_dep ⟨_,u,au,ux⟩ := (ch a x).mp ax
    obtain_dep ⟨_,v,bv,vy⟩ := (ch b y).mp by₀
    exact (ei.relation_l I Z hw my.1 m₁ au bv).trans (ek.relation_l I Z hw m₁ stage.1 ux vy))
  refine_pack ⟨d,Y,K,s,l,h,⟨model,⟨d₀,X₀,K₀,stage,bh,eh⟩,?_⟩,bh,eh⟩
  rintro t x b ⟨a,ta,ax⟩ xb
  obtain_dep ⟨_,v,xv,vb⟩ := (ch x b).mp xb
  have va := bi.1.1.1.2 x v a xv ((ci x a).mpr ax)
  obtain_dep ⟨u,_,bu⟩ := (fn0_function_l kp limit.projection).2.2 b ((stage.2.1 b).mp (bk.1.1.output_mem_of_pairMember vb)).1
  have ht := (t₁ t).mp (q₁.projection.function.bound_l ta).1
  obtain_dep ⟨v,_,tv⟩ := quot.projection.function.2.1 t ((terms t).mpr (nm_term_mono_l Z ht sub))
  exact ⟨u,inj.1.1.2 a v u (send t a v ta tv) (move a b u (va ▸ vb) bu) ▸ tv,bu⟩

/-- 两个标签的规范阶段过渡恰好是同一序数图中已有的有向边。 -/
theorem nm_ord_arrow_l
    {ω i j U G D B p V e q d Y K s l h d' Y' K' s' l' h' ℓ L F C T : M.Domain}
    (old : Nm_ord_chart_d Z ω i U G D B p V e q d Y K s l h)
    (new : Nm_ord_chart_d Z ω j U G D B p V e q d' Y' K' s' l' h')
    (sys : Di_system_d ℓ L B p F V) (limit : Di_limit_d B p F V e C T) (ij : Rd_entry_d i j L)
    (step : ∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p → Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d a b F ↔ Rd_entry_d i j L ∧ x = y))
    (qfun : M.IsSetFunction I q) (kfun : M.IsSetFunctionFromTo I k Y Y')
    (move : ∀ t x y, Nm_stage_value_d s l t x → Nm_stage_value_d s' l' t y → Rd_entry_d x y k)
    (sub : M.MemberSubset i j) :
    ∀ x y a b, Rd_entry_d x a h → Rd_entry_d y b h' → (Rd_entry_d x y k ↔ Rd_entry_d a b F) := by
  intro x y a b xa yb
  obtain_dep ⟨_,_,_,s₀,b₀,_⟩ := old.node
  obtain_dep ⟨_,_,_,s₁,b₁,_⟩ := new.node
  have ⟨_,_,_,_,_,_,t₀,_,_,q₀,_,_,_,_,c₀,_⟩ := old.model
  have ⟨_,_,_,_,_,_,t₁,_,_,q₁,_,_,_,_,c₁,_⟩ := new.model
  obtain_dep ⟨u,hu,ux⟩ := c₀.2 x (b₀.1.1.input_mem_of_pairMember xa)
  obtain_dep ⟨t,tu⟩ := (q₀.projection.range u).mp hu
  have ht := (t₀ t).mp (q₀.projection.function.bound_l tu).1
  obtain_dep ⟨v,hv,tv⟩ := q₁.projection.function.2.1 t ((t₁ t).mpr (nm_term_mono_l Z ht sub))
  obtain_dep ⟨z,hz,vz⟩ := c₁.1.1.2.2 v hv
  have xz := move t x z ⟨u,tu,ux⟩ ⟨v,tv,vz⟩
  obtain_dep ⟨c,_,zc⟩ := b₁.1.1.2.2 z hz
  obtain_dep ⟨m,tm,am⟩ := old.term t x a ⟨u,tu,ux⟩ xa
  obtain_dep ⟨n,tn,cn⟩ := new.term t z c ⟨v,tv,vz⟩ zc
  have ai := ((s₀.2.1 a).mp (b₀.1.1.output_mem_of_pairMember xa)).2
  have bj := ((s₁.2.1 b).mp (b₁.1.1.output_mem_of_pairMember yb)).2
  have cj := ((s₁.2.1 c).mp (b₁.1.1.output_mem_of_pairMember zc)).2
  have ac := (step a c i j m n ai cj am cn).mpr ⟨ij,qfun.2 t m n tm tn⟩
  refine ⟨fun xy => ?_,fun ab => ?_⟩
  · have eq := kfun.1.2 x z y xz xy
    exact (b₁.1.1.1.2 y c b (eq ▸ zc) yb) ▸ ac
  · obtain_dep ⟨w,_,bw⟩ := limit.projection.2.1 b ((s₁.2.1 b).mp (b₁.1.1.output_mem_of_pairMember yb)).1
    have mn := qfun.2 t m n tm tn
    have mw := ((step a b i j m w ai bj am bw).mp ab).2
    obtain_dep ⟨g,ig,spec,_⟩ := di_projection_l Z sys limit s₁
    have bc := ig.2 b c n ((spec b n).mpr ⟨b₁.1.1.output_mem_of_pairMember yb,(mw.symm.trans mn) ▸ bw⟩)
      ((spec c n).mpr ⟨b₁.1.1.output_mem_of_pairMember zc,cn⟩)
    have yz := b₁.1.2 y z c (bc ▸ yb) zc
    exact yz.symm ▸ xz

/-- 原带标签图的每条后继边均有一个内部正规超幂实现。 -/
noncomputable def Nm_ord_iter_d (ω κ U X c ℓ B p F V g H₀ : M.Domain) : Prop :=
  ∀ i j d₀ A R₀ d₁ A' R₁, M.SuccessorOf j i →
    Di_stage_d I B p V i d₀ A R₀ → Di_stage_d I B p V j d₁ A' R₁ →
    ∃ (d Y K d' Y' K' h h' k J a : M.Domain) (m : Smem_d I d Y K)
      (κ₀ U₀ : (smdl_structure_l I (R := K) m.1.2.1).Domain),
      Smap_d I ω c d X Y J ∧ Rd_entry_d κ κ₀.val J ∧ Rd_entry_d U U₀.val J ∧ Nm_measure_d κ₀ U₀ ∧
      Smem_d I d' Y' K' ∧ M.TransitiveSet Y ∧ M.TransitiveSet Y' ∧
      M.IsSetBijectionFromTo I h Y A ∧ M.IsSetBijectionFromTo I h' Y' A' ∧
      Smap_d I ω d d₀ Y A h ∧ Smap_d I ω d' d₁ Y' A' h' ∧ Smap_d I ω d d' Y Y' k ∧
      Nm_normal_step_d Z ω Y K Y' d' k κ₀.val U₀.val a ∧
      (∀ x y b b', Rd_entry_d x b h → Rd_entry_d y b' h' → (Rd_entry_d x y k ↔ Rd_entry_d b b' F)) ∧
      (∀ b z, Rd_entry_d a b h' → Rd_entry_d b z g → Rd_entry_d i z H₀) ∧
      ∀ o z, M.mem o ℓ → (∀ v, ¬ M.mem v o) →
        ((∃ v y b, Rd_entry_d v y J ∧ Rd_entry_d y b h ∧ Rd_entry_d b z g) ↔
          ∃ b, Rd_entry_d b o p ∧ Rd_entry_d b z g)

/-- 在既有的越界序数图上，逐一识别实际后继边及其测度。 -/
theorem nm_frame_iter_l (hZFC : M.Models ZFC)
    {ω κ θ ℓ U X c R L B p F V g Y K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (ol : M.IsOrdinal ℓ)
    (reg : M.IsRegularCardinal I θ) (rank : V_d I θ X) (κX : M.mem κ X) (uX : M.mem U X)
    (measure : Nm_measure_d κ U) (source : Smem_d I c X R)
    (frame : Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K) :
    ∃ A, M.IsSetFunctionFromTo I A ℓ Y ∧ Nm_ord_iter_d Z ω κ U X c ℓ B p F V g A ∧
      ∀ i j x y, M.mem i j → Rd_entry_d i x A → Rd_entry_d j y A → M.mem x y := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨S,G,A,Q,D,E,q,C,T,f,e,space,funs,terms,edge,diag,eqv,quot,_,bf,_,rel,sys,limit,_,_,order,row,step,cone,_⟩ := frame
  have xt := v_transitive_l I rank
  obtain_dep ⟨H₀,fa,as,inc⟩ := nm_seed_table_l Z hw hκ wκ ol space funs (xt κ κX) diag measure.ultra.1.2.1 terms edge eqv quot bf.1.1 rel
  refine ⟨H₀,fa,?_,inc⟩
  intro i j c₀ A₀ R₀ c₁ A₁ R₁ succ s₀ s₁
  have atIndex {i c A R} (s : Di_stage_d I B p V i c A R) : M.mem i ℓ := by
    obtain_dep ⟨x,hx⟩ := s.1.2.1
    exact (sys.index.bound_l ((s.2.1 x).mp hx).2).2
  have hi := atIndex s₀
  have hj := atIndex s₁
  obtain_dep ⟨d,Y,K,s,l,h,left,bh,eh⟩ :=
    nm_ord_chart_l Z hZFC hw hκ wκ hi ol measure space funs xt source diag terms edge eqv quot sys limit row s₀
  obtain_dep ⟨d',Y',K',s',l',h',right,bh',eh'⟩ :=
    nm_ord_chart_l Z hZFC hw hκ wκ hj ol measure space funs xt source diag terms edge eqv quot sys limit row s₁
  obtain_dep ⟨k,t,κ₀,r,a,J,m,κ₁,U₁,κ',seed,ej,theory,ek,kk,uu,native,kκ,ak,normal,ground⟩ :=
    nm_stage_iterate_l Z hZFC hw hκ wκ (ol.mem hi) succ reg rank κX uX measure space funs source diag left.model right.model
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,ty,_,_,_⟩ := left.model
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,ty',my',_,_⟩ := right.model
  have ij := (order i j).mpr ⟨hi,hj,Or.inr succ.predecessor_mem⟩
  refine_pack ⟨d,Y,K,d',Y',K',h,h',k,J,a,m,κ₁,U₁,ej,ek.symm ▸ kk,uu,native,my',ty,ty',bh,bh',eh,eh',
    seed.elementary,ek.symm ▸ normal,?_,?_,?_⟩
  · exact nm_ord_arrow_l Z left right sys limit ij step (fn0_function_l kp quot.projection.function).1
      seed.elementary.1.1 seed.move (fun x hx => (succ x).mpr (Or.inl hx))
  · intro b z ab bz
    obtain_dep ⟨v,rv,bv⟩ := right.term r a b seed.value ab
    obtain_dep ⟨_,w,bw,wz⟩ := (cone b z).mp bz
    have eq := (fn0_function_l kp limit.projection).1.2 b w v bw bv
    exact (as i z).mpr ⟨hi,r,nm_term_mono_l Z seed.seed (ol.transitive j hj),seed.point,v,rv,eq ▸ wz⟩
  · intro o z ho empty
    have os : M.MemberSubset o i := fun v hv => (empty v hv).elim
    constructor
    · rintro ⟨v,y,b,vy,yb,bz⟩
      have vx := ej.1.1.input_mem_of_pairMember vy
      obtain_dep ⟨t,tt,gt⟩ := nm_ground_term_l Z (ℓ := o) hw funs vx
      obtain_dep ⟨x,tx,bx⟩ := left.term t y b ((ground v t y vx (nm_term_mono_l Z tt os) gt).mp vy) yb
      obtain_dep ⟨_,w,bw,wz⟩ := (cone b z).mp bz
      have eq := (fn0_function_l kp limit.projection).1.2 b w x bw bx
      obtain_dep ⟨b',bo,b'x⟩ := (row o x).mpr ⟨ho,t,tt,tx⟩
      exact ⟨b',bo,(cone b' z).mpr ⟨(limit.projection.bound_l b'x).1,x,b'x,eq ▸ wz⟩⟩
    · rintro ⟨b,bo,bz⟩
      obtain_dep ⟨_,x,bx,xz⟩ := (cone b z).mp bz
      obtain_dep ⟨_,t,tt,tx⟩ := (row o x).mp ⟨b,bo,bx⟩
      obtain_dep ⟨v,vx,eval⟩ := nm_empty_ground_l Z space funs empty tt
      obtain_dep ⟨w,wt,wg⟩ := nm_ground_term_l Z (ℓ := o) hw funs vx
      obtain_dep ⟨y,hy,vy⟩ := ej.1.1.2.2 v vx
      obtain_dep ⟨b',_,yb'⟩ := bh.1.1.2.2 y hy
      obtain_dep ⟨x',wx',b'x'⟩ := left.term w y b' ((ground v w y vx (nm_term_mono_l Z wt os) wg).mp vy) yb'
      have ⟨f,s,_,ts,_,_⟩ := tt
      obtain_dep ⟨u,r,wr,cf,_⟩ := wg
      have same : Nm_cmp_d Z U D t w := ⟨κ,measure.ultra.1.2.1,f,s,u,r,ts,wr,fun P _ _ _ m n tm wn => by
        have mv := nm_eval_unique_l Z space funs tt tm (eval P)
        obtain_dep ⟨u',r',b,wr',bn,_⟩ := wn
        have bn := (kpair_injective_l M wr' wr).1 ▸ bn
        obtain_dep ⟨u'',r'',_,wr'',hu,_⟩ := wt
        have fn := (funs u).mp ((kpair_injective_l M wr'' wr).1 ▸ hu)
        have nv := fn.1.2 b n v bn (cf b (fn.input_mem_of_pairMember bn))
        exact (diag m n).mpr ⟨mv.symm ▸ vx,mv.trans nv.symm⟩⟩
      have eq := (quot.projection.kernel_l Z.1 quot.equal tx wx').mpr
        ((eqv t w).mpr ⟨(quot.projection.function.bound_l tx).1,(quot.projection.function.bound_l wx').1,same⟩)
      exact_pack ⟨v,y,b',vy,yb',(cone b' z).mpr ⟨(limit.projection.bound_l b'x').1,x',b'x',eq ▸ xz⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_NormalSupportOrdinalChart
