import YesMetaZFC.SetTheory.Descriptive.Game.WadgeBound
import YesMetaZFC.Model.SetTheory.Images.BorelCode
open scoped YesMetaZFC.Tactic.Slim

/-! # 实数应答的统一序数界向上保持 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
local_alias "I" => kp_pair_l (ZF.modelsKP hM)
local_alias "J" => kp_pair_l (ZF.modelsKP hN)
include hM hN ei ef

theoremₛ Rp_d.image_l {K x y t} (rp : Rp_d I K x y t) : Rp_d J (e K) (e x) (e y) (e t) := by
  have kp := ZF.modelsKP hM
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) hN.1
  refine ⟨?_,fun i v => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := (ef t z).mp hz
    obtain ⟨a,b,p⟩ := rp.1 w hw
    exact ⟨e a,e b,image_kpair_l e ef p⟩
  · intro iv
    obtain ⟨j,c,jc,rfl,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef iv
    obtain ⟨a,b,ja,jb,p,pair,pc⟩ := (rp.2 j c).mp jc
    exact ⟨e a,e b,(edge _ _ _).mp ja,(edge _ _ _).mp jb,e p,image_kpair_l e ef pair,(edge _ _ _).mp pc⟩
  · rintro ⟨a,b,ia,ib,p,pair,pv⟩
    obtain ⟨j,d,jd,rfl,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef ia
    obtain ⟨k,f,kf,eq,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef ib
    obtain ⟨q,c,qc,rfl,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef pv
    exact (edge j c t).mp ((rp.2 j c).mpr ⟨d,f,jd,ei eq ▸ kf,q,
      (image_kpair_iff_l kp hN.1 e ei ef).mpr pair,qc⟩)

theoremₛ wg_edge_image_l {ω B F E V L R K X r x y}
    (base : Baire_d I ω B) (pair : Npair_d I ω K) (hx : M.mem x B) (hy : M.mem y B) :
    Wg_edge_d I ω B F E V L R K X r x y ↔
      Wg_edge_d J (e ω) (e B) (e F) (e E) (e V) (e L) (e R) (e K) (e X) (e r) (e x) (e y) := by
  constructor
  · rintro ⟨t,ht,rp,u,hu,reply,out⟩
    exact ⟨e t,(image_member_l e ei ef).mpr ht,rp.image_l hM hN e ei ef,e u,(image_member_l e ei ef).mpr hu,
      (reply_image_iff_l hM hN e ei ef).mp reply,fun h => out ((image_member_l e ei ef).mp h)⟩
  · rintro ⟨s,_,rp,u,hu,reply,out⟩
    obtain ⟨t,ht,code⟩ := mc_pair_l hM base pair hx hy
    have eq := rp_unique_l J hN.1 rp (code.image_l hM hN e ei ef)
    subst s
    obtain ⟨v,hv,rfl⟩ := (ef B u).mp hu
    exact ⟨t,ht,code,v,hv,(reply_image_iff_l hM hN e ei ef).mpr reply,fun h => out ((image_member_l e ei ef).mpr h)⟩

theoremₛ Wg_short_d.image_l {ω B F E V L R K X ρ}
    (h : Wg_short_d I ω B F E V L R K X ρ) (space : Baire_d J (e ω) (e B)) :
    Wg_short_d J (e ω) (e B) (e F) (e E) (e V) (e L) (e R) (e K) (e X) (e ρ) := by
  have kp := ZF.modelsKP hM
  have edge := image_entry_iff_l e ei ef (KP.exists_pair kp) hN.1
  have mem a b := image_member_l e ei ef (a := a) (b := b)
  refine ⟨h.frame.image_l hM hN e ei ef space,h.pair.image_l hM hN e ei ef,
    (image_ordinal_kp_iff_l e ei ef kp (ZF.modelsKP hN)).mp h.ordinal,(image_subset_iff_l e ei ef).mpr h.infinite,?_⟩
  intro s A hs gr wf
  obtain ⟨r,hr,rfl⟩ := (ef B s).mp hs
  obtain ⟨C,small⟩ := wg_graph_l hM ω B F E V L R K X r
  have exactGraph x y : N.PairMember J (e x) (e y) A ↔ M.PairMember I x y C := by
    rw [gr.2,small.2,mem,mem]
    exact and_congr_right fun hx => and_congr_right fun hy =>
      (wg_edge_image_l hM hN e ei ef h.frame.baire h.pair hx hy).symm
  have rel : N.IsSetRelation J (e C) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (ef C z).mp hz
    obtain ⟨a,b,p⟩ := small.1 w hw
    exact ⟨e a,e b,image_kpair_l e ef p⟩
  have eq : A = e C := by
    apply gr.1.eq_of_pairMember_iff hN.1 rel
    intro x y
    constructor
    · intro xy
      obtain ⟨hx,hy,_⟩ := (gr.2 x y).mp xy
      obtain ⟨u,_,rfl⟩ := (ef B x).mp hx
      obtain ⟨v,_,rfl⟩ := (ef B y).mp hy
      exact (edge u v C).mp ((exactGraph u v).mp xy)
    · intro xy
      obtain ⟨u,v,uv,rfl,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef xy
      exact (exactGraph u v).mpr uv
  subst A
  obtain ⟨α,U,ha,fn,less⟩ := h.bound r C hr small (wf_rel_pull_l hM hN e ei ef wf)
  refine ⟨e α,e U,(mem _ _).mpr ha,image_function_l e ei ef fn,?_⟩
  intro x y i j xy xi yj
  obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef xy
  obtain ⟨c,d,cd,ec,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef xi
  obtain ⟨t,u,tu,et,rfl⟩ := image_entry_pull_l kp hN.1 e ei ef yj
  exact (mem d u).mpr (less a b d u ab (ei ec ▸ cd) (ei et ▸ tu))

end YesMetaZFC.SetTheory.Descriptive
