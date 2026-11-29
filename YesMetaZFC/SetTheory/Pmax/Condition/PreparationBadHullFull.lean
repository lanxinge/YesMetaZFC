import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullFactor
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullRow
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLevyFactor

/-! # 原坏壳投影在全坍缩中的实际行命中 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 坏壳集和载体仍由首段的原名称给出，投影名称来自预先固定的有界段。
    在全坍缩中，每个非半适当首段行的投影命中原阵列中对应的行。 -/
theorem co_lcoll_bad_hull_full_l {ω κ δ θ γ η Vθ Vγ Vη B R C S L Q b A : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (κδ : M.mem κ δ) (δθ : M.mem δ θ) (θγ : M.mem θ γ) (γη : M.mem γ η)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ) (vθ : V_d I θ Vθ)
    (rγ : M.IsRegularCardinal I γ) (sγ : M.IsStrongLimitCardinal I γ) (vγ : V_d I γ Vγ)
    (ordη : M.IsOrdinal η) (early : Lcoll_d I ω κ δ B R)
    (middle : Lcoll_d I ω κ γ C S) (whole : Lcoll_d I ω κ η L Q)
    (empty : ∀ x, ¬ M.mem x b) (array : Ns_nice_array_d I ω κ η Vη b L Q A)
    {G : M.Domain → Prop} (g : Generic_d M L Q L G) :
    let F := extension_l M Z L Q L G
    let IF := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g))
    ∃ (U : M.Domain → Prop) (gu : Generic_d M B R B U),
      let E := extension_l M Z B R B U
      let IE := kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z early).1 Z gu))
      ∃ (a : M.Domain → E.Domain) (e : M.Domain → F.Domain) (j : E.Domain → F.Domain),
        (∀ p, M.mem p B → (U p ↔ G p)) ∧
        (∀ x c, Check_d M b x c → Qval_d M L Q L G c (e x)) ∧
        Function.Injective j ∧ (∀ x y, F.mem y (j x) ↔ ∃ z, E.mem z x ∧ j z = y) ∧
        (∀ x, j (a x) = e x) ∧
        (∀ t X Y, Qval_d M B R B U t X → Qval_d M L Q L G t Y → j X = Y) ∧
        ∀ X n W, Rd_entry_d n W A → (∀ Y, E.mem Y X → E.MemberSubset Y (a κ)) →
          ¬ Sp_semiproper_d IE (a ω) (a κ) X →
          ∃ (H D : E.Domain) (μ s σ : M.Domain) (f T : F.Domain),
            (∀ x, E.mem x H ↔ Ng_mem_d M B R B U Vθ x) ∧
            Co_bad_catalog_d IE (a ω) (a κ) H X D ∧
            Ng_name_d M B Vθ μ ∧ Qval_d M B R B U μ H ∧ Qval_d M B R B U s D ∧
            Qval_d M L Q L G μ (j H) ∧ Qval_d M L Q L G s (j D) ∧
            Lcoll_nice_sub_d M b κ C σ ∧ M.mem σ Vγ ∧ Qval_d M L Q L G σ T ∧
            Co_bad_projection_d IF (e κ) (j H) (j D) f T ∧
            ∀ p, G p → ∃ c τ β q, Check_d M b κ c ∧ M.mem β η ∧ Rd_entry_d β τ W ∧
              Lcoll_nice_sub_d M b κ L τ ∧ M.mem τ Vη ∧ G q ∧ Below_d M L Q L q p ∧
              Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
                ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q := by
  let O := (lcoll_on_order_l Z whole).1
  let Oγ := (lcoll_on_order_l Z middle).1
  let FM := extension_l M Z L Q L G
  have ordγ := rγ.isCardinal.1
  have δγ := ordγ.transitive θ θγ δ δθ
  have subγ := ordη.transitive.memberSubset γη
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) subγ middle whole
  have subδ := lcoll_on_sub_l (ZF.modelsKP Z) (ordγ.transitive.memberSubset δγ) early middle
  obtain ⟨V,gv,d,p,aγ,e,k,dV,pg,restrictγ,dv,ev,_,_,_,_,ki,kf,kc,keepγ,valuesγ⟩ :=
    co_lcoll_factor_over_l CM hw hκ subγ middle whole g
  obtain ⟨U,gu,bδ,pγ,a,eγ,j,_,_,pV,restrictδ,_,eγv,_,_,ji,jf,jc,_,valuesδ,bad⟩ :=
    co_lcoll_bad_hull_factor_l CM hw hκ κδ δθ θγ rγ sγ vγ rθ sθ vθ early middle gv
  have canon x : eγ x = aγ x :=
    (gval_check_map_l Oγ Z gv pV eγ eγv x (aγ x)).mp
      ((gval_check_map_l Oγ Z gv dV aγ dv x (aγ x)).mpr rfl)
  obtain ⟨_,b₀,empty₀,b₀L,top⟩ := lcoll_on_order_l Z whole
  have bEq : b = b₀ := Z.1.eq_of_same_members b b₀ fun x =>
    ⟨fun h => (empty x h).elim,fun h => (empty₀ x h).elim⟩
  have bg : G b := bEq ▸ g.upward p b₀ pg b₀L (top p (g.proper p pg).1)
  have evb := check_map_change_l O Z g pg bg e ev
  have full x y : FM.mem y (k (j x)) ↔ ∃ z, (extension_l M Z B R B U).mem z x ∧ k (j z) = y := by
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := (kf _ _).mp h
      obtain ⟨w,hw,rfl⟩ := (jf _ _).mp hz
      exact ⟨w,hw,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact (kf _ _).mpr ⟨j z,(jf _ _).mpr ⟨z,hz,rfl⟩,rfl⟩
  have midval t X (hX : Qval_d M B R B U t X) :
      Qval_d M C S C V t (j X) := by
    obtain ⟨Y,hY⟩ := name_value_l (R := S) (z := C) (U := V) (subδ.2.2.2.2 t (qval_name_l hX))
    exact (valuesδ t X Y hX hY).symm ▸ hY
  have eval t X (hX : Qval_d M B R B U t X) :
      Qval_d M L Q L G t (k (j X)) := by
    have hY := midval t X hX
    obtain ⟨Y,vY⟩ := name_value_l (R := Q) (z := L) (U := G) (incl.2.2.2.2 t (qval_name_l hY))
    exact (valuesγ t _ Y hY vY).symm ▸ vY
  refine ⟨U,gu,a,e,k ∘ j,fun q hq => (restrictδ q hq).trans (restrictγ q (subδ.1 q hq)),
    evb,ki.comp ji,full,fun x => (congrArg k ((jc x).trans (canon x))).trans (kc x),
    fun t X Y vX vY => qval_unique_l (eval t X vX) vY,?_⟩
  intro X n W row sub neg
  obtain ⟨α,_,vα⟩ := value_name_l X
  obtain ⟨H,D,hH,hD,⟨_,_,μ,s,_,_,nμ,vH,vD,_,_,_,_⟩,f,T,proj,hσ⟩ := bad X α vα sub neg
  obtain ⟨bγ,σ,emptyγ,_,_,nice,σV,vT⟩ := hσ
  have bγEq : bγ = b := Z.1.eq_of_same_members bγ b fun x =>
    ⟨fun h => (emptyγ x h).elim,fun h => (empty x h).elim⟩
  have nice' : Lcoll_nice_sub_d M b κ C σ := bγEq ▸ nice
  obtain ⟨T',vT'⟩ := name_value_l (R := Q) (z := L) (U := G) (incl.2.2.2.2 σ (qval_name_l vT))
  have valT : Qval_d M L Q L G σ (k T) := (valuesγ σ T T' vT vT').symm ▸ vT'
  have proj₀ : Co_bad_projection_d
      (kp_pair_l (ZF.modelsKP (preserves_zf_l Oγ Z gv))) (aγ κ) (j H) (j D) f T :=
    canon κ ▸ proj
  have proj₁ : Co_bad_projection_d
      (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e κ) (k (j H)) (k (j D)) (k f) (k T) := by
    have keep := (keepγ T).mp proj₀.2.1
    rw [← kc κ] at keep ⊢
    exact co_bad_projection_image_l (preserves_zf_l Oγ Z gv) (preserves_zf_l O Z g) k ki kf proj₀ keep
  exact ⟨H,D,μ,s,σ,k f,k T,hH,hD,nμ,vH,vD,eval μ H vH,eval s D vD,nice',σV,valT,proj₁,
    fun p pg => co_lcoll_bad_projection_hit_l Z O g bg pg e evb array row proj₁ valT⟩

end YesMetaZFC.SetTheory.Pmax
