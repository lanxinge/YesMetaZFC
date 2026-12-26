import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 相同实数域上的实数列下拉

从较小模型中任取 ω × ω 与 ω 的双射，两个模型都使用这张图。
在较大模型中交织全部行，再在较小模型中解出唯一的函数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include ei ef

theoremₛ Npair_d.image_l {ω K} (pair : Npair_d I ω K) : Npair_d J (e ω) (e K) := by
  obtain ⟨P,prod,bij⟩ := pair
  refine ⟨e P,image_product_l e ei ef prod,image_injection_l e ei ef bij.1,?_⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := (ef ω i).mp hi
  obtain ⟨a,ha,ab⟩ := bij.2 b hb
  exact ⟨e a,(image_member_l e ei ef).mpr ha,(image_entry_iff_l e ei ef
    (KP.exists_pair (ZF.modelsKP hM)) hN.1 a b K).mp ab⟩

theoremₛ Row_d.image_l {K i w x} (read : Row_d I K i w x) : Row_d J (e K) (e i) (e w) (e x) := by
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1
  refine ⟨?_,fun j v => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (ef x z).mp hz
    obtain ⟨a,b,h⟩ := read.1 p hp
    exact ⟨e a,e b,image_kpair_l e ef h⟩
  · intro jv
    obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef jv
    obtain ⟨k,⟨p,pair,pk⟩,kb⟩ := (read.2 a b).mp ab
    exact ⟨e k,⟨e p,image_kpair_l e ef pair,(edge p k K).mp pk⟩,(edge k b w).mp kb⟩
  · rintro ⟨k,⟨p,pair,pk⟩,kv⟩
    obtain ⟨q,r,qr,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef pk
    obtain ⟨a,b,ab,ea,rfl⟩ := image_kpair_pull_l (ZF.modelsKP hM) hN.1 e ei ef pair
    have eq := ei ea
    subst a
    obtain ⟨r',c,rc,er,rfl⟩ := image_entry_pull_l (ZF.modelsKP hM) hN.1 e ei ef kv
    have eq := ei er
    subst r'
    exact (edge b c x).mp ((read.2 b c).mpr ⟨r,⟨q,ab,qr⟩,rc⟩)

/-- 行下标可取 ω 的任意内部子集。 -/
theoremₛ real_rows_pull_l {ω B D} (base : Baire_d I ω B) (space : Baire_d J (e ω) (e B))
    (dom : M.MemberSubset D ω) {G} (graph : N.IsSetFunctionFromTo J G (e D) (e B)) :
    ∃ g, M.IsSetFunctionFromTo I g D B ∧ e g = G := by
  obtain ⟨K,pair⟩ := npair_exists_l I hM base.1
  have moved := pair.image_l hM hN e ei ef
  obtain ⟨r,hr,code⟩ := array_encode_l J hN space moved ((image_subset_iff_l e ei ef).mpr dom) graph
  obtain ⟨w,hw,rfl⟩ := (ef B r).mp hr
  obtainₛ (point) g, fg, read := ⟪i ∈ D ↦ x ∈ B | Row_d(K,i,w,x)⟫ using I
  case value =>
    intro i hi
    obtain ⟨x,fx,hx⟩ := row_exists_l I hM pair (dom _ hi) ((base.2 w).mp hw)
    exact ⟨x,(base.2 x).mpr fx,hx,fun y hy => row_unique_l I hM.1 hx hy⟩
  have fn : N.IsSetFunctionFromTo J (e g) (e D) (e B) := image_function_l e ei ef fg
  refine ⟨g,fg,Fn0_d.ext_l hN.1 (fn0_of_function_l (ZF.modelsKP hN) fn)
    (fn0_of_function_l (ZF.modelsKP hN) graph) ?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := (ef D a).mp ha
  obtain ⟨x,_,ix⟩ := fg.2.2 i hi
  obtain ⟨y,_,iy⟩ := graph.2.2 _ ha
  have rx := ((read i x).mp ix).2
  have eq := row_unique_l J hN.1 (rx.image_l hM hN e ei ef) (code _ _ iy)
  exact ⟨e x,(image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP hM)) hN.1 i x g).mp ix,eq.symm ▸ iy⟩

end YesMetaZFC.SetTheory.Descriptive
