import YesMetaZFC.SetTheory.Hereditary
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.KP.Kuratowski

/-! # 极限遗传片段中的有界关系图 -/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (modelsKP Z))

/-- 在一个传递小集内取坐标，所有有序对与其编码成员仍有共同的传递小容器。 -/
theorem h_pair_container_l {ω ν S : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω ν) (tr : M.TransitiveSet S) (size : M.CardinalLessOrEqual I S ν) :
    ∃ W, M.TransitiveSet W ∧ M.CardinalLessOrEqual I W ν ∧ M.MemberSubset S W ∧
      ∀ p a b, M.mem a S → M.mem b S → KPair_d M p a b → M.mem p W := by
  let kp := modelsKP Z
  obtain_dep ⟨P,prod⟩ := exists_cartesianProduct Z I S S
  obtain_dep ⟨U,un⟩ := KP.exists_union kp P
  have pν := infinite_product_l I Z hw inf size size prod
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => S⟩
  let φ : BinarySchema 0 := {code := closedₛ .existsE (.existsE (.conj
    (kpair0_m (.bound 3) (.bound 1) .newest) (pair0_m (.bound 2) (.bound 1) .newest)))}
  have read p t : φ.denote ρ p t ↔ ∃ a b, KPair_d M p a b ∧ Pair_d M t a b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,pair0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,gf,gg⟩ := exists_setFunctionFromTo_of_denote Z I φ ρ (source := P) (target := U)
    (fun p hp => by
      obtain_dep ⟨a,_,b,_,code⟩ := (prod p).mp hp
      have code₀ := code
      obtain_dep ⟨s,t,_,ab,_⟩ := code
      exact ⟨t,(read p t).mpr ⟨a,b,code₀,ab⟩⟩)
    (fun p _ t u ht hu => by
      obtain_dep ⟨a,b,pt,ab⟩ := (read p t).mp ht
      obtain_dep ⟨a',b',pu,ab'⟩ := (read p u).mp hu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pu
      exact Z.1.eq_of_same_members t u fun x => (ab x).trans (ab' x).symm)
    (fun p t hp ht => by
      obtain_dep ⟨a,b,code,ab⟩ := (read p t).mp ht
      obtain_dep ⟨s,u,_,ab',pu⟩ := code
      have eq := Z.1.eq_of_same_members u t fun x => (ab' x).trans (ab x).symm
      exact (un t).mpr ⟨p,hp,(pu t).mpr (.inr eq.symm)⟩)
  have onto t (ht : M.mem t U) : ∃ p, M.mem p P ∧ M.PairMember I p t g := by
    obtain_dep ⟨p,hp,htp⟩ := (un t).mp ht
    obtain_dep ⟨a,ha,b,hb,code⟩ := (prod p).mp hp
    have code₀ := code
    obtain_dep ⟨s,d,sa,ab,pd⟩ := code
    rcases (pd t).mp htp with e | e
    · subst t
      obtain_dep ⟨q,qa⟩ := (I).total a a
      have hq := (prod q).mpr ⟨a,ha,a,ha,qa⟩
      have at₀ : Pair_d M s a a := fun x => (sa x).trans ⟨Or.inl,fun h => h.elim id id⟩
      exact ⟨q,hq,(gg q s).mpr ⟨hq,(read q s).mpr ⟨a,a,qa,at₀⟩⟩⟩
    · subst t
      exact ⟨p,hp,(gg p d).mpr ⟨hp,(read p d).mpr ⟨a,b,code₀,ab⟩⟩⟩
  have uν := ordinal_image_bound_l I Z inf.1.1 pν gf onto
  obtain_dep ⟨V,vu⟩ := KP.exists_unionOfTwo kp S U
  obtain_dep ⟨W,wp⟩ := KP.exists_unionOfTwo kp V P
  have ws x (hx : M.mem x S) : M.mem x W := (wp x).mpr (.inl ((vu x).mpr (.inl hx)))
  have wt : M.TransitiveSet W := by
    intro x hx y hy
    rcases (wp x).mp hx with hv | hp
    · rcases (vu x).mp hv with hs | hu
      · exact ws y (tr x hs y hy)
      · obtain_dep ⟨p,hp,xp⟩ := (un x).mp hu
        obtain_dep ⟨a,ha,b,hb,code⟩ := (prod p).mp hp
        exact ws y (((kpair_union_l M code y).mp ⟨x,xp,hy⟩).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
    · exact (wp y).mpr (.inl ((vu y).mpr (.inr ((un y).mpr ⟨x,hp,hy⟩))))
  exact ⟨W,wt,infinite_union_two_l I Z hw inf (infinite_union_two_l I Z hw inf size uν vu) pν wp,ws,
    fun p a b ha hb code => (wp p).mpr (.inr ((prod p).mpr ⟨a,ha,b,hb,code⟩))⟩

/-- 实际笛卡尔积在极限遗传片段内。两侧传递闭包给出固定预算。 -/
theorem h_product_limit_l {ω θ K A B P : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (aK : M.mem A K) (bK : M.mem B K) (prod : M.IsCartesianProduct I P A B) : M.mem P K := by
  obtain_dep ⟨T,α,t,αθ,tα⟩ := (hK A).mp aK
  obtain_dep ⟨U,β,u,βθ,uβ⟩ := (hK B).mp bK
  obtain_dep ⟨ν,νθ,inf,αν,βν⟩ := common_cardinal_l I Z lim.1 wθ αθ βθ
  obtain_dep ⟨f,ff⟩ := tα
  obtain_dep ⟨g,gg⟩ := uβ
  obtain_dep ⟨k,kf⟩ := αν
  obtain_dep ⟨l,lf⟩ := βν
  obtain_dep ⟨S,sp⟩ := KP.exists_unionOfTwo (modelsKP Z) T U
  have tr : M.TransitiveSet S := fun x xs y xy => (sp y).mpr (((sp x).mp xs).elim
    (fun xt => .inl (t.1 x xt y xy)) (fun xu => .inr (u.1 x xu y xy)))
  have size := infinite_union_two_l I Z hw inf (exists_compositionInjection Z I ff kf)
    (exists_compositionInjection Z I gg lf) sp
  obtain_dep ⟨W,wt,wν,_,rows⟩ := h_pair_container_l Z hw inf tr size
  apply (hK P).mpr (hmem_of_subset_l I Z lim wt ?_ νθ wν)
  intro p hp
  obtain_dep ⟨a,ha,b,hb,code⟩ := (prod p).mp hp
  exact rows p a b ((sp a).mpr (.inl (t.1 A t.2.1 a ha))) ((sp b).mpr (.inr (u.1 B u.2.1 b hb))) code

/-- 先在各自的传递包络内取乘积，再由遗传片段的传递性取得有序对。 -/
theorem h_kpair_limit_l {ω θ H p a b : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hc : H_d I θ H)
    (ha : M.mem a H) (hb : M.mem b H) (code : KPair_d M p a b) : M.mem p H := by
  obtain_dep ⟨A,α,aA,αθ,aα⟩ := (hc a).mp ha
  obtain_dep ⟨B,β,bB,βθ,bβ⟩ := (hc b).mp hb
  have aH := (hc A).mpr (hmem_of_subset_l I Z lim aA.1 (fun _ h => h) αθ aα)
  have bH := (hc B).mpr (hmem_of_subset_l I Z lim bB.1 (fun _ h => h) βθ bβ)
  obtain_dep ⟨P,prod⟩ := exists_cartesianProduct Z I A B
  exact h_transitive_l I Z hc P (h_product_limit_l Z hw lim wθ hc aH bH prod) p
    ((prod p).mpr ⟨a,aA.2.1,b,bB.2.1,code⟩)

theorem h_union_limit_l {θ H A U : M.Domain} (lim : M.IsLimitOrdinal θ)
    (layer : H_d I θ H) (aH : M.mem A H) (isUnion : M.IsUnionOf U A) : M.mem U H := by
  obtain_dep ⟨T,ν,tc,νθ,size⟩ := (layer A).mp aH
  refine (layer U).mpr (hmem_of_subset_l I Z lim tc.1 ?_ νθ size)
  intro x hx
  obtain_dep ⟨b,bA,xb⟩ := (isUnion x).mp hx
  exact tc.1 b (tc.1 A tc.2.1 b bA) x xb

theorem h_pair_limit_l {ω θ H A B P : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (layer : H_d I θ H)
    (aH : M.mem A H) (bH : M.mem B H) (pair : Pair_d M P A B) : M.mem P H := by
  obtain_dep ⟨p,tag⟩ := (I).total A B
  have pH := h_kpair_limit_l Z hw lim wθ layer aH bH tag
  obtain_dep ⟨s,t,sa,ab,st⟩ := tag
  have eq := Z.1.eq_of_same_members P t fun x => (pair x).trans (ab x).symm
  exact eq.symm ▸ h_transitive_l I Z layer p pH t ((st t).mpr (.inr rfl))

theorem h_union_two_limit_l {ω θ H A B U : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (layer : H_d I θ H)
    (aH : M.mem A H) (bH : M.mem B H) (read : ∀ x, M.mem x U ↔ M.mem x A ∨ M.mem x B) : M.mem U H := by
  obtain_dep ⟨p,ab⟩ := KP.exists_pair (modelsKP Z) A B
  apply h_union_limit_l Z lim layer (h_pair_limit_l Z hw lim wθ layer aH bH ab)
  intro x
  exact (read x).trans ⟨fun h => h.elim (fun hx => ⟨A,(ab A).mpr (.inl rfl),hx⟩)
    (fun hx => ⟨B,(ab B).mpr (.inr rfl),hx⟩),
    fun ⟨y,yp,xy⟩ => ((ab y).mp yp).elim (fun eq => .inl (eq ▸ xy)) (fun eq => .inr (eq ▸ xy))⟩

/-- 大小有界的一族子集，共用底集的传递闭包。 -/
theorem h_subsets_family_limit_l {ω θ H A B κ : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (layer : H_d I θ H)
    (aH : M.mem A H) (κθ : M.mem κ θ) (size : M.CardinalLessOrEqual I B κ)
    (sub : ∀ x, M.mem x B → M.MemberSubset x A) : M.mem B H := by
  obtain_dep ⟨T,α,tc,αθ,tα⟩ := (layer A).mp aH
  obtain_dep ⟨ν,νθ,inf,αν,κν⟩ := common_cardinal_l I Z lim.1 wθ αθ κθ
  obtain_dep ⟨f,ff⟩ := tα
  obtain_dep ⟨g,gg⟩ := size
  obtain_dep ⟨a,aa⟩ := αν
  obtain_dep ⟨b,bb⟩ := κν
  obtain_dep ⟨V,read⟩ := KP.exists_unionOfTwo (modelsKP Z) T B
  have trans : M.TransitiveSet V := fun x hx y hy => (read y).mpr (.inl (((read x).mp hx).elim
    (fun xt => tc.1 x xt y hy) (fun xb => tc.1 A tc.2.1 y (sub x xb y hy))))
  exact (layer B).mpr (hmem_of_subset_l I Z lim trans (fun x hx => (read x).mpr (.inr hx)) νθ
    (infinite_union_two_l I Z hw inf (exists_compositionInjection Z I ff aa) (exists_compositionInjection Z I gg bb) read))

end YesMetaZFC.SetTheory.ZF
