import YesMetaZFC.SetTheory.Stationary.CountableCommonModel
import YesMetaZFC.SetTheory.Stationary.CountableCommonReals
import YesMetaZFC.SetTheory.Stationary.CountableSharpValue
import YesMetaZFC.SetTheory.Stationary.CountableSharpTower
import YesMetaZFC.SetTheory.Stationary.CountableSharpNamePool
import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured

/-! # 共同扩张中的实际实数基和 sharp 比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}} {F : Structure.{w}}

/-- 两份实数使用相同地面自然数，完整图读取唯一确定其真实像。 -/
private theorem cs_real_image_l (zF : F.Models ZF) {N : Structure}
    (j : N.Domain → F.Domain)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, N.mem b a ∧ j b = x)
    (k : M.Domain → N.Domain) (ki : Function.Injective k)
    (kf : ∀ a x, N.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (i : M.Domain → F.Domain) {ω : M.Domain} (fix : ∀ n, M.mem n ω → j (k n) = i n)
    {y : N.Domain} {x : F.Domain} (fy : Fn0_d (k ω) (k ω) y) (fx : Fn0_d (i ω) (i ω) x)
    (read : Fn_read_d i k y x) : j y = x := by
  have rel : ∀ p, N.mem p y → ∃ a b, KPair_d N p a b := fun p hp => by
    obtain ⟨a,_,b,_,ab⟩ := fy.1 p hp
    exact ⟨a,b,ab⟩
  have rj : F.IsSetRelation (kp_pair_l (ZF.modelsKP zF)) (j y) := fun p hp => by
    obtain ⟨q,hq,rfl⟩ := (jf y p).mp hp
    obtain ⟨a,b,ab⟩ := rel q hq
    exact ⟨j a,j b,image_kpair_l j jf ab⟩
  have trans : Fn_read_d i k y (j y) := by
    intro a b
    apply (image_entries_l j jf rel a b).trans
    constructor
    · rintro ⟨u,v,uv,ua,vb⟩
      obtain ⟨m,hm,rfl⟩ := (kf ω u).mp (fy.bound_l uv).1
      obtain ⟨n,hn,rfl⟩ := (kf ω v).mp (fy.bound_l uv).2
      exact ⟨m,n,(fix m hm).symm.trans ua,(fix n hn).symm.trans vb,uv⟩
    · rintro ⟨m,n,ma,nb,mn⟩
      obtain ⟨a,ha,ea⟩ := (kf ω (k m)).mp (fy.bound_l mn).1
      obtain ⟨b,hb,eb⟩ := (kf ω (k n)).mp (fy.bound_l mn).2
      exact ⟨k m,k n,mn,(fix m (ki ea ▸ ha)).trans ma,(fix n (ki eb ▸ hb)).trans nb⟩
  exact trans.unique_l (ZF.modelsKP zF) read rj (fn0_function_l (ZF.modelsKP zF) fx).1.1

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local notation "N" => cr_structure_l hZFC h
local notation "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)

/-- 同一外层泛型同时给出 T=P[L]、原 V[H] 的满成员呈示和同一个实际实数集。 -/
theorem cr_common_real_model_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (above : M.mem ω m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    (acc : Acc M.mem W)
    {A₀ q C R₀ C₀ S₀ j₀ D f A P₀ : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A₀ q C R₀)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) j₀ C₀ C)
    {b μ : (N).Domain} (ib : Cr_image_d hZFC h W b) (rank : V_d (kp_pair_l (ZF.modelsKP NZ)) μ b)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (rel : Cr_rank_iso_d hZFC h e q j₀ f D b) (nd : Nonempty {x // E.mem x D})
    (modelD : (rt_model_l D nd).Models ZFC) (readA : ∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x)
    (tr : E.TransitiveSet P₀) (fixed : E.MemberSubset (e W) P₀)
    {np : Nonempty {x // E.mem x P₀}} (modelP : (rt_model_l P₀ np).Models ZFC)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H P₀ ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x)
    {B T σ : M.Domain} (product : Fp_product_d Z ω η B T) (name : Rp_name_d Z ω η B σ)
    (bW : M.mem B W) (tW : M.mem T W)
    {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop} (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        let G₀ := fun p => F.mem (j (e p)) H
        let N₀ := extension_l M Z B T B G₀
        Generic_d M B T B G₀ ∧ ∃ A_H, Qval_d M B T B G₀ σ A_H ∧
          ∃ k : M.Domain → N₀.Domain, Function.Injective k ∧
            (∀ a x, N₀.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x) ∧
            (∀ a, Gval_d M B T B G₀ a (k a)) ∧
            ∃ l : N₀.Domain → F.Domain, Function.Injective l ∧
              (∀ a x, F.mem x (l a) ↔ ∃ b, N₀.mem b a ∧ l b = x) ∧
              (∀ a, M.mem a W → l (k a) = j (e a)) ∧
              (∀ a, Acc M.mem a → l (k a) = j (e a)) ∧ l A_H = j A ∧
              ∃ X, F.TransitiveSet X ∧ F.MemberSubset (j P₀) X ∧ F.MemberSubset (j D) X ∧ F.mem H X ∧
                (∀ x, F.mem x X ∧ F.IsOrdinal x ↔ ∃ a, E.mem a P₀ ∧ E.IsOrdinal a ∧ j a = x) ∧
                ∃ nx : Nonempty {x // F.mem x X}, (rt_model_l X nx).Models ZFC := by
  let F := extension_l E z S V S g
  let zF := preserves_zf_l poset.order z gen
  have wW := ZF.v_ordinal_mem_l I Z h.rank above
  have zP := ZFC.models_zf_l modelP
  have low := cr_rank_in_p_l hZFC h z e ei ef above reg strong quot lo map rel ib tr fixed zP trace
  obtain ⟨sP,vP⟩ := cc_poset_in_p_l hZFC h z e ei ef product wW bW tW reg.isLimitOrdinal poset tr fixed zP trace
  obtain ⟨j,ji,jf,jg,H,sub,gH,union,A_H,value,k,ki,kf,kg,reals,onto⟩ :=
    cr_common_real_union_l hZFC h z e ei ef hits reg.isLimitOrdinal inc quot ib rank nb model lo.transitive rel nd modelD readA product name poset gen
  let i := j ∘ e
  have ii : Function.Injective i := ji.comp ei
  have ifull a x : F.mem x (i a) ↔ ∃ b, M.mem b a ∧ i b = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (jf (e a) x).mp hx
      obtain ⟨b,hb,rfl⟩ := (ef a y).mp hy
      exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact (jf _ _).mpr ⟨e b,(ef _ _).mpr ⟨b,hb,rfl⟩,rfl⟩
  have htrace x : F.mem x H ↔ ∃ p, F.mem (i p) H ∧ i p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := (ifull B x).mp (sub x hx)
      exact ⟨p,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain ⟨l,li,lf,fix⟩ := cs_generic_image_l Z zF (product.order_l Z) gH i ii ifull htrace
  have lg a (ha : M.mem a W) := fix k kg a (acc.inv ha)
  have ln a (ha : M.mem a ω) := lg a (v_transitive_l I h.rank ω wW a ha)
  have same : l A_H = j A := zF.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (lf A_H x).mp hx
      obtain ⟨fy,v,hv,read⟩ := onto y hy
      have eq := cs_real_image_l zF l lf k ki kf i ln fy ((reals v).mp hv).1 read
      exact eq.symm ▸ hv
    · intro hx
      obtain ⟨fx,y,hy,read⟩ := (reals x).mp hx
      have eq := cs_real_image_l zF l lf k ki kf i ln (onto y hy).1 fx read
      exact (lf A_H x).mpr ⟨y,hy,eq⟩
  obtain ⟨X,L,trX,keep,lX,readL,ord,nx,zX⟩ := cc_common_model_l z tr sP vP modelP poset.order gen j ji jf jg
  have old {a : M.Domain} (ha : M.mem a W) : F.mem (i a) X :=
    keep _ ((image_member_l j ji jf).mpr (fixed _ ((image_member_l e ei ef).mpr ha)))
  have hX := poset.union_in_model_l hZFC z ei ef gen j ji jf trX lX (old bW) (old tW) readL sub union (ZFC.models_zf_l zX)
  have dX : F.MemberSubset (j D) X := fun x hx => keep x ((image_subset_iff_l j ji jf).mpr low x hx)
  exact ⟨j,ji,jf,jg,H,sub,gH,A_H,value,k,ki,kf,kg,l,li,lf,lg,fix k kg,same,X,trX,keep,dX,hX,ord,nx,zX⟩

/-- 在同一正则比较高度上，左侧 SH31 的实际值和右侧原乘积的实际值给出 SH32。
    同时把地面任务码的成员关系读回原全乘积的顶条件。 -/
theorem cr_common_sharp_at_l (z : E.Models ZF) (zF : F.Models ZF)
    (e : M.Domain → E.Domain) (j : E.Domain → F.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x)
    (ii : Function.Injective (j ∘ e)) (ifull : ∀ a x, F.mem x (j (e a)) ↔ ∃ b, M.mem b a ∧ j (e b) = x)
    {B C σ δ : M.Domain} (product : Fp_product_d Z ω η B C) (name : Rp_name_d Z ω η B σ)
    {H X : F.Domain} (hH : F.MemberSubset H (j (e B)))
    (gen : Generic_d M B C B (fun p => F.mem (j (e p)) H))
    (k : M.Domain → (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain)
    (kg : ∀ a, Gval_d M B C B (fun p => F.mem (j (e p)) H) a (k a))
    (l : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain → F.Domain)
    (li : Function.Injective l)
    (lf : ∀ a x, F.mem x (l a) ↔ ∃ b, (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).mem b a ∧ l b = x)
    (fix : ∀ a, M.mem a W → l (k a) = j (e a))
    (wW : M.mem ω W) (bW : M.mem B W) (δm : M.mem δ m) (acc : Acc M.mem W) (lim : M.IsLimitOrdinal m)
    {c S : M.Domain} (src : Smem_d I c W S) (native : (smdl_structure_l I (R := S) src.1.2.1).Models ZF)
    {q j₀ f D A BN : E.Domain} {b t w r α d : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j₀ f D b) (trD : E.TransitiveSet D) (rank : V_d (kp_pair_l (ZF.modelsKP NZ)) t b)
    (tLim : (N).IsLimitOrdinal t) (αt : (N).mem α t)
    (wc : Cr_rank_copy_d hZFC h e q j₀ f w (e ω)) (rc : Cr_rank_copy_d hZFC h e q j₀ f r A)
    (dc : Cr_rank_copy_d hZFC h e q j₀ f d BN) (αc : Cr_rank_copy_d hZFC h e q j₀ f α (e δ))
    {nb : Nonempty {p // (N).mem p b}} (zb : (rt_model_l b nb).Models ZF) (short : Cr_sharp_club_d NZ w r α d)
    (tr : F.TransitiveSet X) (hX : F.mem H X) (dX : F.MemberSubset (j D) X)
    (fixed : ∀ a, M.mem a W → F.mem (j (e a)) X)
    {nx : Nonempty {x // F.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (regX : (rt_model_l X nx).IsRegularCardinal (kp_pair_l (ZF.modelsKP zX)) ⟨j (e δ),fixed δ (ZF.v_ordinal_mem_l I Z h.rank δm)⟩)
    {A_H E_H : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).Domain}
    (av : Qval_d M B C B (fun p => F.mem (j (e p)) H) σ A_H) (aEq : l A_H = j A)
    (regH : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).IsRegularCardinal
      (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gen))) (k δ))
    (right : Cr_sharp_club_d (preserves_zf_l (product.order_l Z) Z gen) (k ω) A_H (k δ) E_H) :
    F.mem (j BN) X ∧ j BN = l E_H ∧
    ∀ r, M.mem r W → ∀ {o σw σδ σr}, (∀ x, ¬ M.mem x o) →
      Check_d M o ω σw → Check_d M o δ σδ → Check_d M o r σr →
      (E.mem (e r) BN ↔ Forces_d M B C B (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (⟨fun i => [σw,σ,σδ,σr].get i,fun _ => σ⟩ : Env M 4) o) := by
  let O := product.order_l Z
  let zH := preserves_zf_l O Z gen
  have δW := ZF.v_ordinal_mem_l I Z h.rank δm
  have δk : (extension_l M Z B C B (fun p => F.mem (j (e p)) H)).mem (k δ) (k m) := by
    obtain ⟨p,hp⟩ := gen.inhabited
    obtain ⟨l',checks,full,inj⟩ := check_map_l O Z gen hp
    have eq : l' = k := funext fun a => (gval_check_map_l O Z gen hp l' checks a (k a)).mp (kg a)
    subst l'
    exact (image_member_l k inj full).mpr δm
  obtain ⟨_,_,leftShort⟩ := short
  obtain ⟨δ₀,_,_,copy,_,_,_,hw,ha,hδ,hB,_,_,left⟩ :=
    cr_sharp_left_model_l hZFC h z zF rel trD rank tLim αt wc rc dc zb leftShort j ji jf tr dX zX
  have eq := (rel.compare α α δ₀ (e δ) copy αc).1.mp rfl
  subst δ₀
  obtain ⟨H₁,g₁,right⟩ := right
  obtain ⟨hH₁,hg₁⟩ := cr_capture_sharp_club_l Z zF h.rank lim src native bW acc O gen k kg
    (j ∘ e) ii ifull l lf hH (fun _ => Iff.rfl) tr hX fixed zX δk right
  have moved := Cr_sharp_at_d.image_l zH zF l li lf right
  rw [fix ω wW,fix δ δW,aEq] at moved
  obtain ⟨_,valD,cert⟩ := Cr_sharp_at_d.in_transitive_l zF moved tr zX hw ha hδ hH₁ hg₁
  have eqT := Cr_sharp_club_d.eq_l zX regX ⟨_,_,left⟩ ⟨_,_,cert⟩
  have out : j BN = l E_H := (congrArg Subtype.val eqT).trans valD
  refine ⟨hB,out,?_⟩
  intro r hr o sw sd sr empty cw cd cr
  have v := (image_member_l j ji jf (a := e r) (b := BN)).symm
  rw [out,← fix r hr] at v
  exact v.trans ((image_member_l l li lf).trans
    (cr_sharp_top_read_l hZFC name h.omega h.heights product empty cw cd cr gen k kg av regH right).symm)

end YesMetaZFC.SetTheory.Stationary
