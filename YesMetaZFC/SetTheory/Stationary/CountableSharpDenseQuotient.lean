import YesMetaZFC.SetTheory.Stationary.CountableSharpForce

/-! # SH11 读取实际商的稠密度，而非整个商的基数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 实际商只需有一个小的稠密子序。添上原顶元后沿恒等稠密图回收原扩张，
    并逐个保留原任务码、序数列和顶条件查询。 -/
theorem cr_small_dense_top_l {ω η P R W o κ Q T b D σ δ r : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I D κ)
    (p : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (dense : Dense_set_d M Q T Q D)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain)
    (ig : ∀ x, Gval_d M Q T Q S x (i x))
    {σ' : (ext M Z Q T Q S).Domain}
    (name' : Rp_name_d (preserves_zf_l O Z g) (i ω) (i η) (i P) σ') :
    Cr_top_d ω δ P R σ r ↔ Cr_top_d (i ω) (i δ) (i P) (i R) σ' (i r) := by
  let E := ext M Z Q T Q S
  let ZE := preserves_zf_l O Z g
  obtain ⟨Q₀,mem⟩ := KP.exists_insert (ZF.modelsKP Z) D b
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive ω card.2)⟩
  have sz := ZF.infinite_insert_l I Z hw inf size mem
  have sub {x} (hx : M.mem x Q₀) : M.mem x Q :=
    ((mem x).mp hx).elim (fun h => (dense.1 x h).1) (fun e => e.symm ▸ (g.proper b hb).1)
  have nz {x X} (hx : M.mem x X) : x ≠ X := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) X (e ▸ hx)
  let ν : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let φ : BinarySchema 1 := {code := closedₛ entry_m (.bound 1) .newest (.bound 2)}
  obtain ⟨T₀,_,graph⟩ := ZF.exists_setRelationOn_of_denote Z I φ ν Q₀
  have read x y : Entry_d M x y T₀ ↔ M.mem x Q₀ ∧ M.mem y Q₀ ∧ Entry_d M x y T :=
    (graph x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ entry_sat_l M Z.1 ..)
  have O₀ : Cond_order_d M Q₀ T₀ Q₀ :=
    ⟨fun x hx => (read x x).mpr ⟨hx,hx,O.refl x (sub hx)⟩,
      fun x y z hx hy hz xy yz => (read x z).mpr ⟨hx,hz,
        O.trans x y z (sub hx) (sub hy) (sub hz) ((read x y).mp xy).2.2 ((read y z).mp yz).2.2⟩,
      fun x _ xx => (nz ((read x Q₀).mp xx).2.1 rfl).elim⟩
  obtain ⟨F,_,id⟩ := aut_id_l Z Q₀ T₀ Q₀
  have b₀ := (mem b).mpr (Or.inr rfl)
  have top₀ x (hx : M.mem x Q₀) := (read x b).mpr ⟨hx,b₀,top x (sub hx)⟩
  have map : Dmap_d Q₀ T₀ Q₀ Q T Q F := by
    refine dmap_of_order_l O (fun x hx _ => ⟨x,(id x x).mpr ⟨hx,rfl⟩⟩) ?_ ?_ ?_ ?_
    · intro x y xy
      obtain ⟨hx,e⟩ := (id x y).mp xy
      subst y
      exact ⟨⟨hx,nz hx⟩,sub hx,nz (sub hx)⟩
    · exact fun x y v xy xv => ((id x y).mp xy).2.trans ((id x v).mp xv).2.symm
    · intro x y u v xu yv
      obtain ⟨hx,e⟩ := (id x u).mp xu
      obtain ⟨hy,e'⟩ := (id y v).mp yv
      subst u v
      exact ⟨fun h => (read x y).mpr ⟨hx,hy,h⟩,fun h => ((read x y).mp h).2.2⟩
    · intro x hx hne
      obtain ⟨y,yx,hy⟩ := dense.2 x hx hne
      exact ⟨y,y,(id y y).mpr ⟨(mem y).mpr (Or.inl hy),rfl⟩,yx.2.2⟩
  let G := Pull_generic_d M F S
  have gb : G b := ⟨b,(id b b).mpr ⟨b₀,rfl⟩,hb⟩
  have g₀ : Generic_d M Q₀ T₀ Q₀ G :=
    reg_generic_l O₀ O Z (map.regular_l O) g ⟨b,gb⟩
  let U := ext M Z Q₀ T₀ Q₀ G
  let ZU := preserves_zf_l O₀ Z g₀
  obtain ⟨j,jc,_,_⟩ := check_map_l O₀ Z g₀ gb
  have jg x := (gval_check_map_l O₀ Z g₀ gb j jc x (j x)).mpr rfl
  obtain ⟨f,fm,_,fo,fg⟩ := map.ground_l Z O₀ O g
  have fix x : f (j x) = i x := ((fg x (j x)).mp (jg x)).unique_l O Z g (ig x)
  obtain ⟨s,fs⟩ := fo σ'
  let ν₁ : Env U 4 := ⟨fun n => [j ω,j η,j P,s].get n,fun _ => s⟩
  have nat : Rp_name_d ZU (j ω) (j η) (j P) s := by
    let φ := rp_name_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have he : Rp_name_d ZE (f (j ω)) (f (j η)) (f (j P)) (f s) := by rwa [fix,fix,fix,fs]
    exact (rp_name_sat_l ZU ν₁ ..).mp
      ((formula_image_l f fo fm φ ν₁).mpr ((rp_name_sat_l ZE (image_env_l f ν₁) ..).mpr he))
  have old := cr_small_top_l zC (δ := δ) (r := r) hw fa empty row card sz p name O₀ top₀ g₀ gb j jg nat
  let ν₂ : Env U 6 := ⟨fun n => [j ω,j δ,j P,j R,s,j r].get n,fun _ => s⟩
  let φ₂ := cr_top_m (.bound 0 : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have left : Formula.satisfies ν₂ φ₂ ↔ Cr_top_d (j ω) (j δ) (j P) (j R) s (j r) := cr_top_sat_l ZU ν₂ ..
  have right : Formula.satisfies (image_env_l f ν₂) φ₂ ↔
      Cr_top_d (f (j ω)) (f (j δ)) (f (j P)) (f (j R)) (f s) (f (j r)) := cr_top_sat_l ZE (image_env_l f ν₂) ..
  rw [fix,fix,fix,fix,fix,fs] at right
  exact old.trans (left.symm.trans ((formula_image_l f fo fm φ₂ ν₂).trans right))

end YesMetaZFC.SetTheory.Stationary
