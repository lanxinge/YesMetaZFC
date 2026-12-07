import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalQuotient

/-! # 共同原始商中规范类以下整个初段的良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_rp_asymm_l {X κ U R f g : M.Domain}
    (base : Base_d κ U) (proper : ∀ A, M.mem A U → ∃ i, M.mem i A) (Rmem : Rd_fun_d .mem X X X R)
    (ff : Fn0_d κ X f) (gf : Fn0_d κ X g)
    (fg : Rp_rel_d I X U R f g) (gg : Rp_rel_d I X U R g f) : False := by
  obtain_dep ⟨A,aU,ab⟩ := fg
  obtain_dep ⟨B,bU,ba⟩ := gg
  obtain_dep ⟨C,cU,ca,cb⟩ := base.meet A B aU bU
  obtain_dep ⟨i,ic⟩ := proper C cU
  obtain_dep ⟨x,_,y,_,ix,iy,xy⟩ := ab i (ca i ic)
  obtain_dep ⟨v,_,w,_,iv,iw,vw⟩ := ba i (cb i ic)
  have ex := (fn0_function_l K ff).1.2 i w x iw ix
  have ey := (fn0_function_l K gf).1.2 i v y iv iy
  have xl := ((cl_mem_graph_l K Rmem).mp xy).2.2
  have yl : M.mem y x := ex ▸ ey ▸ ((cl_mem_graph_l K Rmem).mp vw).2.2
  obtain_dep ⟨D,hD⟩ := KP.exists_pair K x y
  obtain_dep ⟨s,sD,min⟩ := KP.mem_minimal_exists_d K ⟨x,(hD x).mpr (.inl rfl)⟩
  rcases (hD s).mp sD with rfl | rfl
  · exact min y ((hD y).mpr (.inr rfl)) yl
  · exact min x ((hD x).mpr (.inl rfl)) xl

/-- 共同原始商中 g_π 以下的整个初段由实际集合图坍塌到 π 的原满射值域。
    后继滤基只需相对正规性和尾集，证明不使用整个商的良基性。 -/
theorem cl_canonical_initial_in_l {X κ γ p U R G c P C T g b : M.Domain}
    (cover : Cl_kp_cover_d Z X) (base : Base_d κ U) (proper : ∀ A, M.mem A U → ∃ i, M.mem i A)
    (inSource : M.MemberSubset U X) (normal : Cl_normal_d X κ U)
    (tail : ∀ n, M.mem n κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i)
    (ok : M.IsOrdinal κ) (o : M.IsOrdinal γ)
    (kX : M.mem κ X) (γX : M.mem γ X) (pX : M.mem p X) (pf : Fn0_d κ γ p)
    (onto : M.IsSetSurjectiveOnto I p κ γ) (Rmem : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (model : Rp_model_d I κ X U R c G P C T) (cg : Cl_canonical_d γ p g) (gb : Rd_entry_d g b P) :
    ∃ D J,
      (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧ Wc_iso_d D T γ J ∧
      ∀ x β, Rd_entry_d x β J ↔ M.mem x D ∧ M.mem β γ ∧
        ∃ f, M.mem f G ∧ Cl_canonical_d β p f ∧ Rd_entry_d f x P := by
  have gf := model.map.functions g (model.map.projection.input_mem_of_pairMember gb)
  let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let η : Env M 2 := ⟨Fin.cases b (fun _ => T),fun _ => T⟩
  obtain_dep ⟨D,cut⟩ := ZF.separation_exists_d Z ψ η C
  have below x : M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have γsub : M.MemberSubset γ X := by
    obtain_dep ⟨B,_,_,sub,inside,tr,_,_,_⟩ := cover [γ] (by simpa using γX)
    exact fun a ha => sub a (tr γ (inside γ (by simp)) a ha)
  have choose a (aγ : M.mem a γ) : ∃ f x, M.mem f G ∧ Cl_canonical_d a p f ∧ Rd_entry_d f x P ∧ M.mem x D := by
    obtain_dep ⟨f,fX,ff,cf⟩ := cl_canonical_cover_l Z cover kX (γsub a aγ) pX (o.mem aγ)
    have fG := (pool f).mpr ⟨fX,ff⟩
    obtain_dep ⟨x,xC,fx⟩ := model.map.projection.2.2 f fG
    obtain_dep ⟨n,nκ,na⟩ := onto a aγ
    exact_pack ⟨f,x,fG,cf,fx,(below x).mpr ⟨xC,(model.relation f g x b fx gb).mpr
      (cl_canonical_less_l Z base Rmem tail o aγ nκ na ff gf cf cg)⟩⟩
  have name x (xD : M.mem x D) : ∃ a f, M.mem a γ ∧ M.mem f G ∧ Cl_canonical_d a p f ∧ Rd_entry_d f x P := by
    obtain_dep ⟨xC,xb⟩ := (below x).mp xD
    obtain_dep ⟨h,hx⟩ := (model.map.range x).mp xC
    obtain_dep ⟨hX,hf⟩ := (pool h).mp (model.map.projection.input_mem_of_pairMember hx)
    obtain_dep ⟨a,f,aγ,fX,ff,cf,eq⟩ := cl_canonical_predecessor_l Z cover base inSource normal Rmem ok o kX γX pX hX pf hf cg
      ((model.relation h g x b hx gb).mp xb)
    have fG := (pool f).mpr ⟨fX,ff⟩
    obtain_dep ⟨y,_,fy⟩ := model.map.projection.2.2 f fG
    have ex := (rp_kernel_l I Z.1 base model.map hx fy).mpr eq
    exact_pack ⟨a,f,aγ,fG,cf,ex.symm ▸ fy⟩
  have compare {a d f h x y} (aγ : M.mem a γ) (dγ : M.mem d γ)
      (fG : M.mem f G) (hG : M.mem h G) (cf : Cl_canonical_d a p f) (ch : Cl_canonical_d d p h)
      (fx : Rd_entry_d f x P) (hy : Rd_entry_d h y P) : Rd_entry_d x y T ↔ M.mem a d := by
    have ff := ((pool f).mp fG).2
    have hf := ((pool h).mp hG).2
    have forward {a d f h} (ad : M.mem a d) (aγ : M.mem a γ) (dγ : M.mem d γ)
        (ff : Fn0_d κ X f) (hf : Fn0_d κ X h) (cf : Cl_canonical_d a p f) (ch : Cl_canonical_d d p h) :
        Rp_rel_d I X U R f h := by
      obtain_dep ⟨n,nκ,na⟩ := onto a aγ
      exact cl_canonical_less_l Z base Rmem tail (o.mem dγ) ad nκ na ff hf cf ch
    apply (model.relation f h x y fx hy).trans
    refine ⟨fun fh => ?_,fun ad => forward ad aγ dγ ff hf cf ch⟩
    rcases o.wellOrder.linear.compare a aγ d dγ with eq | ad | da
    · have e := Z.1.eq_of_same_members a d eq
      subst d
      have ef := cl_canonical_unique_l Z ff hf cf ch
      subst h
      exact (cl_rp_asymm_l Z base proper Rmem ff ff fh fh).elim
    · exact ad
    · exact (cl_rp_asymm_l Z base proper Rmem ff hf fh (forward da dγ aγ hf ff ch cf)).elim
  let φ : BinarySchema 4 := {code := closedₛ .conj (.mem .newest (.bound 2)) (Formula.existsMem (.bound 3)
    (.conj (cl_canonical_m (.bound 1) (.bound 5) .newest) (rd_entry0_m .newest (.bound 2) (.bound 6))))}
  let ρ : Env M 4 := ⟨fun i => [γ,G,p,P].get i,fun _ => P⟩
  have read x a : φ.denote ρ x a ↔ M.mem a γ ∧ ∃ f, M.mem f G ∧ Cl_canonical_d a p f ∧ Rd_entry_d f x P := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_mem_iff,cl_canonical_sat_l K,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨J,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := γ)
    (fun x hx => by
      obtain_dep ⟨a,f,aγ,fG,cf,fx⟩ := name x hx
      exact ⟨a,(read x a).mpr ⟨aγ,f,fG,cf,fx⟩⟩)
    (fun x _ a d hx hy => by
      obtain_dep ⟨aγ,f,fG,cf,fx⟩ := (read x a).mp hx
      obtain_dep ⟨dγ,h,hG,ch,hx⟩ := (read x d).mp hy
      have none : ¬ Rd_entry_d x x T := fun xt => by
        have fh := (model.relation f f x x fx fx).mp xt
        exact cl_rp_asymm_l Z base proper Rmem ((pool f).mp fG).2 ((pool f).mp fG).2 fh fh
      rcases o.wellOrder.linear.compare a aγ d dγ with eq | ad | da
      · exact Z.1.eq_of_same_members a d eq
      · exact (none ((compare aγ dγ fG hG cf ch fx hx).mpr ad)).elim
      · exact (none ((compare dγ aγ hG fG ch cf hx fx).mpr da)).elim)
    (fun x a _ h => ((read x a).mp h).1)
  have tab x a := (rows x a).trans (and_congr_right fun _ => read x a)
  refine ⟨D,J,below,⟨o.transitive,fn0_of_function_l K fn,?_,?_,?_⟩,tab⟩
  · intro a aγ
    obtain_dep ⟨f,x,fG,cf,fx,xD⟩ := choose a aγ
    exact ⟨x,xD,(tab x a).mpr ⟨xD,aγ,f,fG,cf,fx⟩⟩
  · intro x _ y _ a _ xa ya
    obtain_dep ⟨_,_,f,fG,cf,fx⟩ := (tab x a).mp xa
    obtain_dep ⟨_,_,h,hG,ch,hy⟩ := (tab y a).mp ya
    have eq := cl_canonical_unique_l Z ((pool f).mp fG).2 ((pool h).mp hG).2 cf ch
    exact model.map.projection.1.2 f x y fx (eq.symm ▸ hy)
  · intro x _ y _ a _ d _ xa yd
    obtain_dep ⟨_,aγ,f,fG,cf,fx⟩ := (tab x a).mp xa
    obtain_dep ⟨_,dγ,h,hG,ch,hy⟩ := (tab y d).mp yd
    exact compare aγ dγ fG hG cf ch fx hy

/-- 由工作行与正规滤基造出实际共同原商及其一个完整规范初段。 -/
theorem cl_canonical_initial_l {X κ γ p U : M.Domain}
    (cover : Cl_kp_cover_d Z X) (base : Base_d κ U) (proper : ∀ A, M.mem A U → ∃ i, M.mem i A)
    (inSource : M.MemberSubset U X) (normal : Cl_normal_d X κ U)
    (tail : ∀ n, M.mem n κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i)
    (ok : M.IsOrdinal κ) (o : M.IsOrdinal γ)
    (kX : M.mem κ X) (γX : M.mem γ X) (pX : M.mem p X) (pf : Fn0_d κ γ p)
    (onto : M.IsSetSurjectiveOnto I p κ γ) :
    ∃ R G c P C T g b D J,
      Rd_fun_d .mem X X X R ∧ (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f) ∧
      Rp_model_d I κ X U R c G P C T ∧ Cl_canonical_d γ p g ∧ Rd_entry_d g b P ∧
      (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧ Wc_iso_d D T γ J ∧
      ∀ x β, Rd_entry_d x β J ↔ M.mem x D ∧ M.mem β γ ∧
        ∃ f, M.mem f G ∧ Cl_canonical_d β p f ∧ Rd_entry_d f x P := by
  obtain_dep ⟨g,gX,gf,cg⟩ := cl_canonical_cover_l Z cover kX γX pX o
  obtain_dep ⟨R,Rmem⟩ := rd_fun_exists_l K .mem X X X
  obtain_dep ⟨G,c,P,C,T,pool,model⟩ := rp_family_model_l I Z base gX gf R
  obtain_dep ⟨b,_,gb⟩ := model.map.projection.2.2 g ((pool g).mpr ⟨gX,gf⟩)
  obtain_dep ⟨D,J,below,iso,read⟩ := cl_canonical_initial_in_l Z cover base proper inSource normal tail
    ok o kX γX pX pf onto Rmem pool model cg gb
  exact_pack ⟨R,G,c,P,C,T,g,b,D,J,Rmem,pool,model,cg,gb,below,iso,read⟩

end YesMetaZFC.SetTheory.Pmax
