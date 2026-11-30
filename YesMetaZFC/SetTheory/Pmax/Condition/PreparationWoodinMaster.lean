import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinRefutation
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullMaster

/-! # 原平稳交选出的主条件给出 Woodin 反证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在外部可枚举的背景里，两次取泛型分别用于从原平稳交选壳和接受实际主条件。
    两次都用同一个已识别的像偏序。 -/
theorem co_woodin_bad_master_false_l
    {ω κ δ θ γ ζ η L A R B V N S F i δ' W H P Q C J B₀ R₀ b w k μ s α α' ν σ r q τ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (wκ : M.mem ω κ) (κδ : M.mem κ δ)
    (δθ : M.mem δ θ) (θγ : M.mem θ γ) (γζ : M.mem γ ζ) (ζL : M.mem ζ L) (δη : M.mem δ η)
    (rδ : M.IsRegularCardinal I δ) (sδ : M.IsStrongLimitCardinal I δ)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ)
    (rη : M.IsRegularCardinal I η) (sη : M.IsStrongLimitCardinal I η)
    (limL : M.IsLimitOrdinal L) (rankL : V_d I L V) (rank : V_d I η A)
    (rankδ : V_d I δ W) (rankθ : V_d I θ H)
    (strong : Wd_closed_strength_d Z ω δ L A R B V N S F i δ')
    (early : Lcoll_d I ω κ δ B₀ R₀) (mid : Lcoll_d I ω κ γ C J) (bound : Lcoll_d I ω κ ζ P Q)
    (empty : ∀ x, ¬ M.mem x b) (cw : Check_d M b ω w) (ck : Check_d M b κ k)
    (HX : M.mem H A) (μX : M.mem μ A) (sX : M.mem s A) (αX : M.mem α A)
    (nμ : Ng_name_d M B₀ H μ) (ns : Name_d M B₀ s) (nα : Name_d M B₀ α)
    (nν : Name_d M C ν) (nσ : Name_d M C σ) (nτ : Name_d M P τ) (rC : M.mem r C)
    (cat : Forces_d M B₀ R₀ B₀ co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ α).push s) b)
    (proj : Forces_d M C J C co_bad_proj_m (co_bad_proj_env_l k μ s ν σ) r)
    (qr : Below_d M P Q P q r)
    (hit : Forces_d M P Q P (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases k (Fin.cases σ (fun _ => τ)),fun _ => P⟩ q)
    (τV : M.mem τ V) (row : Rd_entry_d α α' i) (rowτ : Rd_entry_d τ b α') :
    False := by
  let K₀ := ZF.modelsKP Z
  let I₀ := kp_pair_l K₀
  let oL := limL.1
  let oζ := oL.mem ζL
  let oγ := oζ.mem γζ
  have δγ := oγ.transitive θ θγ δ δθ
  have δζ := oζ.transitive γ γζ δ δγ
  have δL := oL.transitive ζ ζL δ δζ
  have wδ := rδ.isCardinal.1.transitive κ κδ ω wκ
  have wη := rη.isCardinal.1.transitive δ δη ω wδ
  have κη := rη.isCardinal.1.transitive δ δη κ κδ
  have ζδ' := strong.above ζ ζL
  have ζincl := strong.critical.ordinal_image.transitive.memberSubset ζδ'
  have WH := ZF.v_mono_l I₀ Z rankδ rankθ (rθ.isCardinal.1.transitive.memberSubset δθ)
  have WVL := ZF.v_mono_l I₀ Z rankδ rankL (oL.transitive.memberSubset δL)
  obtain ⟨bX,rX⟩ := (lcoll_on_inacc_v_mem_l CM hw wη rη sη κη rank).2
    δ δ B₀ R₀ δη (fun _ h => h) early
  obtain ⟨_,_,_,dst,map,_,zn⟩ := strong.models
  obtain ⟨P',pN,eP⟩ := map.1.1.2.2 B₀ bX
  obtain ⟨Q',qN,eQ⟩ := map.1.1.2.2 R₀ rX
  obtain ⟨H',hN,eH⟩ := map.1.1.2.2 H HX
  let ny : Nonempty {x // M.mem x N} := ⟨⟨H',hN⟩⟩
  let E := rt_model_l N ny
  let CE := zn.membership_l I₀ Z hw dst ny
  let ZE := ZFC.models_zf_l CE
  let P₀ : E.Domain := ⟨P',pN⟩
  let Q₀ : E.Domain := ⟨Q',qN⟩
  let H₀ : E.Domain := ⟨H',hN⟩
  obtain ⟨whole,_,w₀,_,_,wval,_,_,_⟩ :=
    co_woodin_lcoll_image_l CM hw wκ κδ δη rη sη rank strong early ny (C := P₀) (Q := Q₀) eP eQ
  obtain ⟨O,b',emp,bP,topP⟩ := lcoll_on_order_l Z whole
  have eqb : b' = b := Z.1.eq_of_same_members _ _ (fun x =>
    ⟨fun h => (emp x h).elim,fun h => (empty x h).elim⟩)
  have bP' : M.mem b P' := eqb ▸ bP
  have top : ∀ a, M.mem a P' → Entry_d M a b Q' := eqb ▸ topP
  let t₀ : E.Domain := ⟨b,strong.transitive P' pN b bP'⟩
  obtain ⟨tr,bounds,cover⟩ := co_woodin_shell_carrier_l Z CM hw wκ κδ δθ rθ sθ rankθ rankδ rankL
    rank rη.isLimitOrdinal strong early ny (C := P₀) (T := H₀) eP eH
  obtain ⟨D,d,lift⟩ := co_woodin_shell_extension_l Z hw strong ny CE (w := w₀) (H := H₀)
    (C := P₀) (U := Q₀) (t := t₀) wval O bP' tr bounds
  obtain ⟨Pow,hPow⟩ := ZF.exists_powerSet Z P'
  obtain ⟨J₁,hJ₁⟩ := KP.exists_pair K₀ H H'
  obtain ⟨J₂,hJ₂⟩ := KP.exists_insert K₀ J₁ κ
  obtain ⟨J₃,hJ₃⟩ := KP.exists_insert K₀ J₂ Pow
  obtain ⟨_,K,rankK,seedK⟩ := ZF.v_cover_l I₀ Z J₃
  have trK := v_transitive_l I₀ rankK
  have hK : M.mem H K :=
    trK _ seedK H ((hJ₃ H).mpr (.inl ((hJ₂ H).mpr (.inl ((hJ₁ H).mpr (.inl rfl))))))
  have h'K : M.mem H' K :=
    trK _ seedK H' ((hJ₃ H').mpr (.inl ((hJ₂ H').mpr (.inl ((hJ₁ H').mpr (.inr rfl))))))
  have κK : M.mem κ K := trK _ seedK κ ((hJ₃ κ).mpr (.inl ((hJ₂ κ).mpr (.inr rfl))))
  have powK : M.mem Pow K := trK _ seedK Pow ((hJ₃ Pow).mpr (.inr rfl))
  have all D (dP : M.MemberSubset D P') : M.mem D K := trK _ powK D ((hPow D).mpr dP)
  have PK : M.MemberSubset P' K := trK _ (all P' (fun _ h => h))
  have oldCheck β s (βκ : M.mem β κ) (cs : Check_d M b β s) : M.mem s W :=
    lcoll_check_v_mem_l CM rδ rankδ empty β s (rδ.isCardinal.1.transitive κ κδ β βκ) cs
  obtain ⟨C₁,c₁,r₁⟩ := co_woodin_shell_selection_club_l CM hw (v_transitive_l I₀ rank) strong
    (D := D.val) eH (trK _ h'K) (cover τ τV) d
  obtain ⟨C₂,c₂,r₂⟩ := co_trace_club_l CM hw O bP' ck (trK _ κK) all
    (fun β s h hs => trK _ hK s (WH s (oldCheck β s h hs))) c₁
  have qP : M.mem q P' := (lcoll_on_sub_l K₀ ζincl bound whole).1 q qr.1
  have qpos : q ≠ P' := fun h => KP.mem_irrefl_d K₀ P' (h ▸ qP)
  obtain ⟨G,g,qg⟩ := internal_generic_l O enum onto qP qpos
  have bg := g.upward q b qg bP' (top q qP)
  obtain ⟨e,ev,ef,ei⟩ := check_map_l O Z g bg
  have club := co_shell_club_ground_l Z O hw (lcoll_on_closed_l CM hw whole).2.1 g bg c₂ e ei ef ev
  obtain ⟨a,X,X₀,_,p₂,p₀,μ₀,c,aκ,_,_,xC,_,trace,old,small,_,_,p₂q,master,_,nμ₀,ca,_,pτ,
    p₀B,cut,atom⟩ := co_lcoll_bad_master_l CM hw hκ (oγ.transitive.memberSubset δγ)
      (oζ.transitive.memberSubset γζ) ζincl early mid bound whole empty ck nμ ns nν nσ nτ rC proj qr hit
      (trK _ κK) PK (trK _ hK) g qg bg e ei ef ev club
  have xc := (image_member_l e ei ef).mp xC
  obtain ⟨Y,yD,yread,τY,seed⟩ := r₁ X (r₂ X xc).1
  have traceShell := (r₂ X xc).2
  obtain ⟨C',U',t,q',h,T,X',u,v,ξ,ep,eq,et,eq₀,_,ex,eT,eX,points,carrier,shell,catalog,mem,tc,qt,
    names,_,uω,vκ,uc,vc⟩ := co_lcoll_woodin_bad_catalog_l CM hw wκ κδ δη rδ sδ rη sη rank rankδ rankL
      limL δL strong early empty cw ck μX sX αX HX (fun x h => ((old x).mp h).2) small nμ ns nα
      nμ₀ p₀B cat atom ny
  have ePC : C' = P₀ := Subtype.ext (map.1.1.1.2 B₀ C'.val P' ep eP)
  have eQU : U' = Q₀ := Subtype.ext (map.1.1.1.2 R₀ U'.val Q' eq eQ)
  have eHT : T = H₀ := Subtype.ext (map.1.1.1.2 H T.val H' eT eH)
  have eb : t = t₀ := Subtype.ext et
  subst C' U' T t
  let p : E.Domain := ⟨p₂,strong.transitive P' pN p₂ p₂q.1⟩
  let τ₀ : E.Domain := ⟨τ,strong.cover τ τV⟩
  let a₀ : E.Domain := ⟨a,strong.transitive v.val v.property a (vκ.symm ▸ aκ)⟩
  let c₀ : E.Domain := ⟨c,strong.cover c (WVL c (oldCheck a c aκ ca))⟩
  have rowEq : (ξ.bound 4).val = α' := map.1.1.1.2 α _ _ (ex 4) row
  have row₀ : Entry_d M τ₀.val t₀.val (ξ.bound 4).val := rowEq.symm ▸ rowτ
  have q'P : M.mem q'.val P' := mem.1
  have pp₀ : Below_d M P' Q' P' p₂ q'.val :=
    ⟨p₂q.1,p₂q.2.1,(whole.2.2 p₂ q'.val).mpr ⟨p₂q.1,q'P,
      fun x hx => ((cut x).mp (eq₀ ▸ hx)).1⟩⟩
  obtain ⟨G',g',pg'⟩ := internal_generic_l O enum onto p₂q.1 p₂q.2.1
  have bg' := g'.upward p₂ b pg' bP' (top p₂ p₂q.1)
  have nt : Name_d M P' τ₀.val := (lcoll_on_sub_l K₀ ζincl bound whole).2.2.2.2 τ nτ
  exact co_woodin_bad_selected_l CM hw rank rη.isLimitOrdinal rankL limL δL rδ rankδ WH strong ny ZE
    (C := P₀) (U := Q₀) (t := t₀) (w := u) (k := v) (a := a₀) (c := c₀) (τ := τ₀) (p := p)
    O tc empty uω (vκ.symm ▸ κδ) (vκ.symm ▸ aκ) lift yD yread τY seed eX points old
    (fun β h => trace β (vκ ▸ h)) (vκ.symm ▸ traceShell) master ξ names carrier shell catalog mem qt
    uc vc ca nt row₀ pp₀ pτ g' bg' pg'

end YesMetaZFC.SetTheory.Pmax
