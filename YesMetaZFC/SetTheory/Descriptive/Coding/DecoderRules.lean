import YesMetaZFC.SetTheory.Descriptive.Coding.DecoderAddress
open scoped YesMetaZFC.Tactic.Slim

/-! # 由解码方程推出逐行编码

下标 a 可以是任一真初段或全域。使用 Q 的整行作为对角代入的全部
实数代表，因而没有对实数满射作右逆选择。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω B F E V L R K z o p γ H : M.Domain}
  (base : Baire_d I ω B) (pair : Npair_d I ω K) (onto : Ao_onto_d I B γ p)
  (dec : Mc_decoder_d I ω B F E V L R K z o p γ H)
include base pair dec

theoremₛ Mc_decoder_d.first_l {r} (hr : M.mem r B) :
    ∃ c, M.mem c B ∧ ∀ i y, M.mem i γ → M.mem y B →
      (Mc_hit_d H c i y ↔ ∃ u v, M.mem u B ∧ M.mem v B ∧
        Alt_reply_d I true ω B F E V L R r u v ∧ Mc_hit_d H u i y) := by
  obtain ⟨c,hc,addr⟩ := mc_addr_l hZF base pair dec.empty_tag dec.one_tag hr hr hr
  refine ⟨c,hc,fun i y hi hy => (dec.rule c i y hc hi hy).trans ⟨?_,?_⟩⟩
  · rintro (⟨r',x,claim,_⟩ | ⟨d,hd,step,hit⟩)
    · exact (dec.distinct (claim.injective_l hZF base pair addr).2.1).elim
    rcases step with ⟨x,y,claim⟩ | ⟨r',claim,v,hv,reply⟩ | ⟨r',x,claim,_⟩ | ⟨r',claim,_⟩
    · exact (dec.distinct (claim.injective_l hZF base pair addr).2.1).elim
    · have eq := (claim.injective_l hZF base pair addr).2.2.1
      exact ⟨d,v,hd,hv,eq ▸ reply,hit⟩
    · exact (dec.distinct (addr.injective_l hZF base pair claim).1).elim
    · exact (dec.distinct (addr.injective_l hZF base pair claim).1).elim
  · rintro ⟨u,v,hu,hv,reply,hit⟩
    exact Or.inr ⟨u,hu,Or.inr (Or.inl ⟨r,addr,v,hv,reply⟩),hit⟩

include onto

theoremₛ Mc_decoder_d.insert_l {c a t} (hc : M.mem c B) (ha : M.mem a γ) (ht : M.mem t B) :
    ∃ d, M.mem d B ∧ ∀ i y, M.mem i γ → M.mem y B →
      (Mc_hit_d H d i y ↔ Mc_hit_d H c i y ∨ i = a ∧ y = t) := by
  obtain ⟨x,hx,xa⟩ := onto.2 a ha
  obtain ⟨d,hd,addr⟩ := mc_addr_l hZF base pair dec.empty_tag dec.empty_tag hc hx ht
  refine ⟨d,hd,fun i y hi hy => (dec.rule d i y hd hi hy).trans ⟨?_,?_⟩⟩
  · rintro (⟨c',x',claim,xi⟩ | ⟨u,hu,step,hit⟩)
    · obtain ⟨_,_,_,ex,ey⟩ := claim.injective_l hZF base pair addr
      exact Or.inr ⟨onto.1.1.2 x i a (ex ▸ xi) xa,ey⟩
    rcases step with ⟨x',y',claim⟩ | ⟨r,claim,_⟩ | ⟨r,x',claim,_⟩ | ⟨r,claim,_⟩
    · exact Or.inl ((claim.injective_l hZF base pair addr).2.2.1 ▸ hit)
    · exact (dec.distinct (addr.injective_l hZF base pair claim).2.1).elim
    · exact (dec.distinct (addr.injective_l hZF base pair claim).1).elim
    · exact (dec.distinct (addr.injective_l hZF base pair claim).1).elim
  · rintro (hit | ⟨rfl,rfl⟩)
    · exact Or.inr ⟨c,hc,Or.inl ⟨x,t,addr⟩,hit⟩
    · exact Or.inl ⟨c,x,addr,xa⟩

theoremₛ Mc_decoder_d.scan_l {r a c} (hc : M.mem c B)
    (kind : (∃ x, Mc_addr_d I B K c o z r x x ∧ Rd_entry_d x a p) ∨
      (Mc_addr_d I B K c o o r r r ∧ a = γ)) :
    ∀ i y, M.mem i γ → M.mem y B → (Mc_hit_d H c i y ↔
      ∃ d, M.mem d B ∧ Mc_next_d I ω B F E V L R K z o p r a d ∧ Mc_hit_d H d i y) := by
  have tag : ∃ j x, Mc_addr_d I B K c o j r x x :=
    kind.elim (fun ⟨x,addr,_⟩ => ⟨z,x,addr⟩) (fun h => ⟨o,r,h.1⟩)
  obtain ⟨j,x,addr⟩ := tag
  intro i y hi hy
  refine (dec.rule c i y hc hi hy).trans ⟨?_,?_⟩
  · rintro (⟨_,_,claim,_⟩ | ⟨d,hd,step,hit⟩)
    · exact (dec.distinct (claim.injective_l hZF base pair addr).1).elim
    refine ⟨d,hd,?_,hit⟩
    rcases step with ⟨_,_,claim⟩ | ⟨_,claim,_⟩ | ⟨r',x',claim,a',_,xa',next⟩ | ⟨r',claim,next⟩
    · exact (dec.distinct (claim.injective_l hZF base pair addr).1).elim
    · exact (dec.distinct (claim.injective_l hZF base pair addr).1).elim
    · rcases kind with ⟨u,code,ua⟩ | ⟨code,_⟩
      · obtain ⟨_,_,er,ex,_⟩ := claim.injective_l hZF base pair code
        have ea := onto.1.1.2 u a' a (ex ▸ xa') ua
        exact er ▸ ea ▸ next
      · exact (dec.distinct (claim.injective_l hZF base pair code).2.1).elim
    · rcases kind with ⟨u,code,_⟩ | ⟨code,eq⟩
      · exact (dec.distinct (code.injective_l hZF base pair claim).2.1).elim
      · exact (claim.injective_l hZF base pair code).2.2.1 ▸ eq.symm ▸ next
  · rintro ⟨d,hd,next,hit⟩
    refine Or.inr ⟨d,hd,Or.inr (Or.inr ?_),hit⟩
    rcases kind with ⟨u,code,ua⟩ | ⟨code,eq⟩
    · exact Or.inl ⟨r,u,code,a,onto.1.output_mem_of_pairMember ua,ua,next⟩
    · exact Or.inr ⟨r,code,eq ▸ next⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Mc_decoder_d.rules_l {ω B F E V L R K z o p γ H}
    (base : Baire_d I ω B) (pair : Npair_d I ω K) (onto : Ao_onto_d I B γ p)
    (ord : M.IsOrdinal γ) (dec : Mc_decoder_d I ω B F E V L R K z o p γ H) :
    Mc_rules_d I ω B F E V L R γ H := by
  refine ⟨fun _ _ _ => dec.insert_l hZF base pair onto,fun _ => dec.first_l hZF base pair,?_⟩
  intro r hr
  letₛ Q := ⟪w ∈ (γ × B as P) | ∃ a ∈ γ, ∃ u ∈ B, KPair_d(w,a,u) ∧ Mc_slot_d(B,K,z,o,p,r,a,u)⟫ using I
  have slot a u (ha : M.mem a γ) (hu : M.mem u B) : Rd_entry_d a u Q ↔ Mc_slot_d I B K z o p r a u := by
    constructor
    · rintro ⟨w,pair,hw⟩
      obtain ⟨_,a',_,u',_,pair',data⟩ := (hQ w).mp hw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact data
    · intro h
      obtain ⟨w,pair⟩ := (I).total a u
      exact ⟨w,pair,(hQ w).mpr ⟨(hP w).mpr ⟨a,ha,u,hu,pair⟩,a,ha,u,hu,pair,h⟩⟩
  have convert (a : M.Domain) (sub : M.MemberSubset a γ) (i y) :
      (∃ d, M.mem d B ∧ Mc_next_d I ω B F E V L R K z o p r a d ∧ Mc_hit_d H d i y) ↔
        Mc_flow_d I ω B F E V L R H r Q a i y := by
    constructor
    · rintro ⟨d,hd,⟨b,hb,u,hu,h,reply⟩,hit⟩
      exact ⟨b,hb,u,hu,(slot b u (sub b hb) hu).mpr h,d,hd,reply,hit⟩
    · rintro ⟨b,hb,u,hu,h,d,hd,reply,hit⟩
      exact ⟨d,hd,⟨b,hb,u,hu,(slot b u (sub b hb) hu).mp h,reply⟩,hit⟩
  refine ⟨Q,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,xa⟩ := onto.2 a ha
    obtain ⟨u,hu,addr⟩ := mc_addr_l hZF base pair dec.one_tag dec.empty_tag hr hx hx
    exact ⟨u,hu,(slot a u ha hu).mpr ⟨x,addr,xa⟩⟩
  · intro a u ha hu au i y hi hy
    exact (dec.scan_l hZF base pair onto hu (Or.inl ((slot a u ha hu).mp au)) i y hi hy).trans
      (convert a (ord.transitive a ha) i y)
  · obtain ⟨c,hc,addr⟩ := mc_addr_l hZF base pair dec.one_tag dec.one_tag hr hr hr
    exact ⟨c,hc,fun i y hi hy =>
      (dec.scan_l hZF base pair onto hc (Or.inr ⟨addr,rfl⟩) i y hi hy).trans
        (convert γ (fun _ h => h) i y)⟩

/-- 从非零序数的一个实数满射直接构造编码系统。
操作条件和解码表的存在不依赖 AD。 -/
theoremₛ mc_rules_l {ω B γ p} (base : Baire_d I ω B)
    (ord : M.IsOrdinal γ) (onto : Ao_onto_d I B γ p) :
    ∃ F E V L R H, Alt_base_d I ω B F E V L R ∧ Mc_rules_d I ω B F E V L R γ H := by
  obtain ⟨F,E,V,L,R,frame⟩ := alt_base_l hZF base
  obtain ⟨K,pair⟩ := npair_exists_l I hZF base.1
  obtain ⟨_,_,H,dec⟩ := mc_decoder_l hZF base F E V L R K p γ
  exact ⟨F,E,V,L,R,H,frame,dec.rules_l hZF base pair onto ord⟩

/-- 编码引理的逐行版本。同一张表处理全部关系，不对每行选取唯一代表。 -/
theoremₛ mc_coding_l {ω B γ p} (base : Baire_d I ω B) (ord : M.IsOrdinal γ)
    (onto : Ao_onto_d I B γ p) (ad : AD_d I) :
    ∃ H, ∀ D, (∀ i, M.mem i γ → ∃ y, M.mem y B ∧ Rd_entry_d i y D) →
      ∃ c, Mc_code_d B γ H D c := by
  obtain ⟨_,_,_,_,_,H,frame,rules⟩ := mc_rules_l hZF base ord onto
  exact ⟨H,fun _ => rules.code_l hZF frame ord ad⟩

end YesMetaZFC.SetTheory.Descriptive
