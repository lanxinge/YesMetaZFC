import YesMetaZFC.Model.SetTheory.EM.CollapseRealSeed
import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalHeight
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.LargeMeasureOrder

/-! # 传递项模型的确切相对层 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative LargeCardinal Descriptive Ideal
universe u
variable {M : Structure.{u}}

/-- 上界来自嵌入的序数部分，下界来自实际的全长种子序列。比较只用实际函数图。 -/
theorem er_height_l (z : M.Models ZF) {C X k κ α H e : M.Domain}
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (ord : ∀ a x, Rd_entry_d a x k → (M.IsOrdinal a ↔ M.IsOrdinal x))
    (oκ : M.IsOrdinal κ) (oα : M.IsOrdinal α)
    (cutC : ∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x)
    (cutX : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) e κ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e κ)
    (sub : M.MemberSubset H κ) (cover : ∀ x, M.mem x H → ∃ a, Rd_entry_d a x k) : α = κ := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  rcases Structure.IsOrdinal.trichotomy z.1 oα oκ (KP.difference_exists_d kp) (KP.intersection_exists_d kp α κ) with h | h | h
  · exact z.1.eq_of_same_members α κ h
  · obtain_dep ⟨Y,yr⟩ := ZF.exists_range_of_setFunction z I kf.1.1 kf.1.2.1
    have kb : M.IsSetBijectionFromTo I k C Y := ⟨⟨⟨kf.1.1,kf.1.2.1,fun a ha =>
      (kf.1.2.2 a ha).imp fun x hx => ⟨(yr x).mpr ⟨a,hx.2⟩,hx.2⟩⟩,kf.2⟩,fun x hx =>
      ((yr x).mp hx).imp fun a ax => ⟨kf.1.input_mem_of_pairMember ax,ax⟩⟩
    obtain_dep ⟨j,jb,js⟩ := ZF.exists_inverseBijectionWithPairs z I kb
    have eY := en.mono_target_l I (fun x hx => (yr x).mpr (cover x hx))
    obtain_dep ⟨g,gf,gs⟩ := ZF.exists_compositionFunction z I eY jb.1.1
    have into i a (ia : Rd_entry_d i a g) : M.mem a α := by
      obtain_dep ⟨_,x,ix,xa⟩ := (gs i a).mp ia
      have ax := (js x a).mp xa
      exact (cutC a).mpr ⟨kf.1.input_mem_of_pairMember ax,(ord a x ax).mpr (oκ.mem (sub x (en.output_mem_of_pairMember ix)))⟩
    have g₀ : M.IsSetFunctionFromTo I g κ α := ⟨gf.1,gf.2.1,fun i hi =>
      (gf.2.2 i hi).imp fun a ha => ⟨into i a ha.2,ha.2⟩⟩
    have up i j a b (ij : M.mem i j) (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) : M.mem a b := by
      obtain_dep ⟨_,x,ix,xa⟩ := (gs i a).mp ia
      obtain_dep ⟨_,y,jy,yb⟩ := (gs j b).mp jb
      exact (km a b x y ((js x a).mp xa) ((js y b).mp yb)).mpr
        (inc.2 i (en.input_mem_of_pairMember ix) j (en.input_mem_of_pairMember jy) ij x y ix jy)
    obtain_dep ⟨a,ha,ax⟩ := g₀.2.2 α h
    exact (nm_no_drop_l I z oκ g₀ up α a ax ha).elim
  · obtain_dep ⟨g,gs⟩ := ZF.exists_restriction z I k α
    have gf := gs.isSetFunctionFromTo kf.1 (fun a ha => ((cutC a).mp ha).1)
    have g₀ : M.IsSetFunctionFromTo I g α κ := ⟨gf.1,gf.2.1,fun a ha => (gf.2.2 a ha).imp fun x hx =>
      ⟨(cutX x).mpr ⟨hx.1,(ord a x ((gs.2 a x).mp hx.2).2).mp ((cutC a).mp ha).2⟩,hx.2⟩⟩
    have up i j a b (ij : M.mem i j) (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) : M.mem a b :=
      (km i j a b ((gs.2 i a).mp ia).2 ((gs.2 j b).mp jb).2).mp ij
    obtain_dep ⟨a,ha,ax⟩ := g₀.2.2 κ h
    exact (nm_no_drop_l I z oα g₀ up κ a ax ha).elim

theorem er_ordinal_l (z : M.Models ZF) {C X k : M.Domain}
    (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    {a x} (ax : Rd_entry_d a x k) : M.IsOrdinal a ↔ M.IsOrdinal x := by
  let p : (rt_model_l C nc).Domain := ⟨a,kf.input_mem_of_pairMember ax⟩
  let q : (rt_model_l X nx).Domain := ⟨x,kf.output_mem_of_pairMember ax⟩
  let σ : Env (rt_model_l C nc) 1 := ⟨fun _ => p,fun _ => p⟩
  let τ : Env (rt_model_l X nx) 1 := ⟨fun _ => q,fun _ => q⟩
  let φ := KP.ord0_m (.newest : Term 1)
  have d := KP.ord0_delta_l (.newest : Term 1)
  have l := (rt_model_delta_l trC nc d σ).trans (KP.ord0_sat_l (ZF.modelsKP z) _ .newest)
  have r := (rt_model_delta_l trX nx d τ).trans (KP.ord0_sat_l (ZF.modelsKP z) _ .newest)
  exact l.symm.trans ((elem φ (KP.ord0_m_freeClosed _ rfl) σ τ (fun _ => ax)).trans r)

/-- 短项模型的序型证书已在原取值域上。把序数嵌入限制到坍塌截口，
    得到与该证书同一个良序的实际双射。 -/
theorem er_height_from_order_l (z : M.Models ZF) {C X k α O δ g : M.Domain}
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (ord : ∀ a x, Rd_entry_d a x k → (M.IsOrdinal a ↔ M.IsOrdinal x))
    (oa : M.IsOrdinal α) (od : M.IsOrdinal δ)
    (cut : ∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x)
    (range : ∀ x, M.mem x O ↔ M.IsOrdinal x ∧ ∃ a, Rd_entry_d a x k)
    (gb : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) g O δ)
    (gm : ∀ x y a b, Rd_entry_d x a g → Rd_entry_d y b g → (M.mem x y ↔ M.mem a b)) :
    α = δ ∧ ∀ a x, Rd_entry_d a x k → M.IsOrdinal a → Rd_entry_d x a g := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtain_dep ⟨f,fs⟩ := ZF.exists_restriction z I k α
  have ff := fs.isSetFunctionFromTo kf.1 (fun a ha => ((cut a).mp ha).1)
  have f₀ : M.IsSetFunctionFromTo I f α O := ⟨ff.1,ff.2.1,fun a ha => (ff.2.2 a ha).imp fun x hx => by
    have ax := ((fs.2 a x).mp hx.2).2
    exact ⟨(range x).mpr ⟨(ord a x ax).mp ((cut a).mp ha).2,a,ax⟩,hx.2⟩⟩
  obtain_dep ⟨j,jf,js⟩ := ZF.exists_compositionFunction z I f₀ gb.1.1
  have read a ξ : Rd_entry_d a ξ j ↔ M.mem a α ∧ ∃ x, Rd_entry_d a x k ∧ Rd_entry_d x ξ g :=
    (js a ξ).trans ⟨fun ⟨ha,x,ax,h⟩ => ⟨ha,x,((fs.2 a x).mp ax).2,h⟩,
      fun ⟨ha,x,ax,h⟩ => ⟨ha,x,(fs.2 a x).mpr ⟨ha,ax⟩,h⟩⟩
  have jmem a b ξ η (aξ : Rd_entry_d a ξ j) (bη : Rd_entry_d b η j) : M.mem a b ↔ M.mem ξ η := by
    obtain_dep ⟨_,x,ax,xξ⟩ := (read a ξ).mp aξ
    obtain_dep ⟨_,y,by₀,yη⟩ := (read b η).mp bη
    exact (km a b x y ax by₀).trans (gm x y ξ η xξ yη)
  have jb : M.IsSetBijectionFromTo I j α δ := ⟨⟨jf,fun a b ξ aξ bξ => by
    obtain_dep ⟨_,x,ax,xξ⟩ := (read a ξ).mp aξ
    obtain_dep ⟨_,y,by₀,yξ⟩ := (read b ξ).mp bξ
    exact kf.2 a b x ax ((gb.1.2 x y ξ xξ yξ).symm ▸ by₀)⟩,fun ξ hξ => by
    obtain_dep ⟨x,hx,xξ⟩ := gb.2 ξ hξ
    obtain_dep ⟨ox,a,ax⟩ := (range x).mp hx
    have ha := (cut a).mpr ⟨kf.1.input_mem_of_pairMember ax,(ord a x ax).mpr ox⟩
    exact ⟨a,ha,(read a ξ).mpr ⟨ha,x,ax,xξ⟩⟩⟩
  obtain_dep ⟨l,lf,ls⟩ := ZF.exists_inverseBijectionWithPairs z I jb
  have down := nm_no_drop_l I z od lf.1.1 (fun i j a b ij ia jb =>
    (jmem a b i j ((ls i a).mp ia) ((ls j b).mp jb)).mpr ij)
  have up := nm_no_drop_l I z oa jf (fun i j a b ij ia jb => (jmem i j a b ia jb).mp ij)
  have eq : α = δ := by
    rcases Structure.IsOrdinal.trichotomy z.1 oa od (KP.difference_exists_d kp) (KP.intersection_exists_d kp α δ) with h | h | h
    · exact z.1.eq_of_same_members α δ h
    · obtain_dep ⟨a,ha,αa⟩ := lf.1.1.2.2 α h
      exact (down α a αa ha).elim
    · obtain_dep ⟨ξ,hξ,dξ⟩ := jf.2.2 δ h
      exact (up δ ξ dξ hξ).elim
  refine ⟨eq,fun a x ax ha => ?_⟩
  have aα := (cut a).mpr ⟨kf.1.input_mem_of_pairMember ax,ha⟩
  obtain_dep ⟨ξ,hξ,xξ⟩ := gb.1.1.2.2 x ((range x).mpr ⟨(ord a x ax).mp ha,a,ax⟩)
  have aξ := (read a ξ).mpr ⟨aα,x,ax,xξ⟩
  rcases Structure.IsOrdinal.trichotomy z.1 ha (od.mem hξ) (KP.difference_exists_d kp) (KP.intersection_exists_d kp a ξ) with h | h | h
  · exact (z.1.eq_of_same_members a ξ h).symm ▸ xξ
  · exact (down ξ a ((ls ξ a).mpr aξ) h).elim
  · exact (up a ξ aξ h).elim

/-- 固定传递种子后从真实初等嵌入反映相对可构造性；精确指标由坍塌自身的序数截口给出。 -/
theorem er_relative_cut_l (z : M.Models ZF) {C X S k : M.Domain}
    (trC : M.TransitiveSet C)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zC : (rt_model_l C nc).Models ZF) (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (fix : Rd_entry_d S S k)
    (all : ∀ x : (rt_model_l X nx).Domain, La_d (⟨S,kf.output_mem_of_pairMember fix⟩ : (rt_model_l X nx).Domain) x) :
    ∃ α, M.IsOrdinal α ∧ (∀ x, M.mem x α ↔ M.mem x C ∧ M.IsOrdinal x) ∧ Ja_value_d S α C := by
  let U := rt_model_l C nc
  let N := rt_model_l X nx
  let s : U.Domain := ⟨S,kf.input_mem_of_pairMember fix⟩
  let t : N.Domain := ⟨S,kf.output_mem_of_pairMember fix⟩
  obtain_dep ⟨α,Y,oa,cutC,lev,iff⟩ := ja_transitive_recognition_l z trC nc zC s
  have eq : Y = C := iff.mpr (fun x => by
    obtain_dep ⟨y,hy,xy⟩ := kf.2.2 x.val x.property
    let σ : Env U 2 := ⟨Fin.cases s (fun _ => x),fun _ => s⟩
    let τ : Env N 2 := ⟨Fin.cases t (fun _ => ⟨y,hy⟩),fun _ => t⟩
    let φ := la_m (.bound (0 : Fin 2)) (.bound 1)
    exact (la_sat_l (ZF.modelsKP zC) σ (.bound 0) (.bound 1)).mp
      ((elem φ (la_m_freeClosed _ _ rfl rfl) σ τ (Fin.cases fix (fun _ => xy))).mpr
        ((la_sat_l (ZF.modelsKP zX) τ (.bound 0) (.bound 1)).mpr (all ⟨y,hy⟩))))
  exact ⟨α,oa,cutC,eq ▸ lev⟩

variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- SH31 的同一个实际短项商坍塌成整个相对层。
    原 club 枚举逐点等于这张坍塌图在不可分辨元上的限制。 -/
theorem Ep_height_d.relative_collapse_l
    {ω κ δ e c X B R K₀ S H J D Cw Sw T Dw K Cf Q S₁ P T₀ A F : M.Domain}
    (height : Ep_height_d I ω δ e c X B B R K₀)
    (level : Ja_value_d S κ X) (tc : Tc_d B S) (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω) (realFn : ∀ x, M.mem x B → Fn0_d ω ω x) (source : Smem_d I c X R)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S₁ P T₀ J A F)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H)
    (en : M.IsSetFunctionFromTo I e κ H) (hH : M.MemberSubset H κ) (ωδ : M.MemberSubset ω δ)
    (ωX : M.mem ω X) {nx : Nonempty {x // M.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,weak.point⟩)
    (code : ∀ x : (rt_model_l X nx).Domain, Op_d (⟨B,weak.point⟩ : (rt_model_l X nx).Domain) x)
    (sX : (rt_model_l X nx).Domain) (sXS : sX.val = S) (all : ∀ x, La_d sX x)
    (standard : Omega_std_d ω) :
    ∃ L V C₀ T₁ P₀ A₀ f₀ E₀ q Q₀ v R₀ C f k j,
      Bp_initial_d I e δ L ∧ Et_flat_d I ω c X B V C₀ T₁ P₀ A₀ f₀ ∧
      Et_quotient_d A₀ f₀ X R E₀ q Q₀ v R₀ ∧ Wc_iso_d Q₀ R₀ C f ∧ Ja_value_d S δ C ∧
      M.IsSetInjectionFromTo I k C X ∧
      (∀ a x, Rd_entry_d a x k ↔ ∃ q, Rd_entry_d q a f ∧ Rd_entry_d q x v) ∧
      (∀ a, M.mem a C ↔ ∃ x, ∃ s : Bq_term_m I ω B κ T L, Rd_entry_d a x k ∧
        Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x) ∧
      M.IsSetBijectionFromTo I j δ K₀ ∧ M.IsNormalOrdinalSequence I j δ ∧ Oc_club_d δ K₀ ∧
      (∀ i a, Rd_entry_d i a j ↔ M.mem i δ ∧ ∃ x, Rd_entry_d i x e ∧ Rd_entry_d a x k) ∧
      ∃ c' R', Smem_d I c' C R' ∧ Bp_set_d I ω c' C B B K₀ J D ∧ Mc_indiscernible_d I ω c' C B B K₀ ∧
        (∀ a, M.mem a C → M.MemberSubset a B → Rd_entry_d a a k) := by
  obtain_dep ⟨C₀,T₁,L,V,P₀,A₀,f₀,O,E,F₀,g,j,E₀,q,Q₀,v,R₀,init,res,seeds,flat,quo,os,_,_,gb,gm,js,jb,normal,club,_⟩ := height
  let kp := ZF.models_kpi_l z
  have tr := ja_transitive_l S kp tc.1 level
  have ord := ja_ordinal_subset_l kp tc.1 oκ level
  have reals : M.MemberSubset B X := fun x hx => ja_seed_l S kp level x (tc.1 B tc.2.1 x hx)
  have sub : M.MemberSubset L H := fun x hx =>
    ((init x).mp hx).elim fun i hi => en.output_mem_of_pairMember hi.2
  have lκ : M.MemberSubset L κ := fun x hx => hH x (sub x hx)
  obtain_dep ⟨C,f,k,iso,kf,chart,range,km,nc,zC,elem⟩ := bq_collapse_l z hw oκ source tr ord reals
    weak family bp ind sub lκ ωX zX space code standard flat seeds quo
  have fixed := er_real_seed_l z tc hw realFn tr iso.transitive ωX weak.point zX space kf km elem standard
    (fun x hx => (range x).mpr (flat.seed_l z hw source tr ((seeds x).mpr (Or.inl hx))))
  have fix := fixed.1
  have fix_real_set a (ha : M.mem a C) (sub : M.MemberSubset a B) : Rd_entry_d a a k := by
    obtain_dep ⟨x,hx,ax⟩ := kf.1.2.2 a ha
    have bb := fixed.2 B tc.2.1
    let φ := Formula.subset (.bound (0 : Fin 2)) (.bound 1)
    let ξ : Env (rt_model_l C nc) 2 :=
      ⟨Fin.cases ⟨a,ha⟩ (fun _ => ⟨B,kf.1.input_mem_of_pairMember bb⟩),fun _ => ⟨a,ha⟩⟩
    let η : Env (rt_model_l X nx) 2 :=
      ⟨Fin.cases ⟨x,hx⟩ (fun _ => ⟨B,weak.point⟩),fun _ => ⟨x,hx⟩⟩
    have test := elem φ (by simp [φ,Formula.subset,Definitional.Formula.FreeClosed]) ξ η (Fin.cases ax (fun _ => bb))
    have left := (rt_model_delta_l iso.transitive nc (φ := φ) (.atom ..) ξ).trans
      (Formula.satisfies_subset_iff _ (.bound 0) (.bound 1))
    have right := (rt_model_delta_l tr nx (φ := φ) (.atom ..) η).trans
      (Formula.satisfies_subset_iff _ (.bound 0) (.bound 1))
    have xb : M.MemberSubset x B := right.mp (test.mp (left.mpr sub))
    have eq := z.1.eq_of_same_members a x fun y => by
      have read (yb : M.mem y B) := km y a y x (fixed.2 y (tc.1 B tc.2.1 y yb)) ax
      exact ⟨fun ya => (read (sub y ya)).mp ya,fun yx => (read (xb y yx)).mpr yx⟩
    exact eq.symm ▸ ax
  have sEq : (⟨S,kf.1.output_mem_of_pairMember fix⟩ : (rt_model_l X nx).Domain) = sX := Subtype.ext sXS.symm
  obtain_dep ⟨α,oa,cut,lev⟩ := er_relative_cut_l z iso.transitive zC zX kf.1 elem fix (sEq.symm ▸ all)
  have erord a x := er_ordinal_l z iso.transitive tr kf.1 elem (a := a) (x := x)
  have rv x : (∃ a, Rd_entry_d a x v) ↔ ∃ a, Rd_entry_d a x k := by
    refine ⟨fun ⟨a,ax⟩ => ?_,fun ⟨b,bx⟩ => ?_⟩
    · obtain_dep ⟨b,_,ab⟩ := iso.function.2.1 a (quo.values.bound_l ax).1
      exact ⟨b,(chart b x).mpr ⟨a,ab,ax⟩⟩
    · obtain_dep ⟨a,_,ax⟩ := (chart b x).mp bx
      exact ⟨a,ax⟩
  have oRange x := (os x).trans (and_congr_right fun _ => rv x)
  obtain_dep ⟨ad,ordGraph⟩ := er_height_from_order_l z kf km erord oa normal.1.1.1.1 cut oRange gb gm
  have enum i a : Rd_entry_d i a j ↔ M.mem i δ ∧ ∃ x, Rd_entry_d i x e ∧ Rd_entry_d a x k := by
    constructor
    · intro ia
      obtain_dep ⟨x,ix,xa⟩ := (js i a).mp ia
      have ia' := (res.2 i x).mp ix
      obtain_dep ⟨ox,b,bx⟩ := (oRange x).mp (gb.1.1.input_mem_of_pairMember xa)
      have ba := gb.1.1.1.2 x b a (ordGraph b x bx ((erord b x bx).mpr ox)) xa
      exact ⟨ia'.1,x,ia'.2,ba ▸ bx⟩
    · rintro ⟨hi,x,ix,ax⟩
      exact (js i a).mpr ⟨x,(res.2 i x).mpr ⟨hi,ix⟩,ordGraph a x ax
        ((erord a x ax).mpr (oκ.mem (hH x (en.output_mem_of_pairMember ix))))⟩
  obtain ⟨u₀⟩ := (rt_model_l C nc).nonempty
  obtain_dep ⟨c',R',struct,mem⟩ := smdl_membership_l (M := M) I z ⟨u₀.val,u₀.property⟩
  have bp' := bp_elementary_rebase_l z ⟨struct,mem⟩ source iso.transitive tr elem kf km hw standard
    (fixed.2 B tc.2.1) (fun x hx => fixed.2 x (tc.1 B tc.2.1 x hx)) oκ hH bp ind family jb.1.1 normal.1 ωδ (by
      intro a ha
      obtain_dep ⟨i,_,ia⟩ := jb.2 a ha
      obtain_dep ⟨_,x,ix,ax⟩ := (enum i a).mp ia
      exact ⟨x,en.output_mem_of_pairMember ix,ax⟩)
  refine_pack ⟨L,V,C₀,T₁,P₀,A₀,f₀,E₀,q,Q₀,v,R₀,C,f,k,j,init,flat,quo,iso,ad ▸ lev,kf,chart,?_,jb,normal,club,enum,c',R',⟨struct,mem⟩,bp'.1,bp'.2,fix_real_set⟩
  intro a
  constructor
  · intro ha
    obtain_dep ⟨x,_,ax⟩ := kf.1.2.2 a ha
    obtain_dep ⟨t,tx⟩ := (range x).mp ⟨a,ax⟩
    obtain_dep ⟨s,sx⟩ := bq_reverse_l z hw source tr weak flat (fun y hy => (seeds y).mp hy) lκ standard tx
    exact ⟨x,s,ax,sx⟩
  · rintro ⟨x,_,ax,_⟩
    exact kf.1.input_mem_of_pairMember ax

end YesMetaZFC.SetTheory.Internal
