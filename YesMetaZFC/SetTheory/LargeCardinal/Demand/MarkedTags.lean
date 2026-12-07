import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberTable
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush

/-! # 实际逐坐标配对及有限标签图 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 配对词的实际条目方程。 -/
set_predicate Td_zip_d / td_zip_m (t a b) in M :=
  ⟪∀ i p, rd_entry0_sat_l(i,p,b) ↔ ∃ x y,
    rd_entry0_sat_l(i,x,t) ∧ rd_entry0_sat_l(i,y,a) ∧ kpair0_sat_l(p,x,y)⟫

/-- 两条实际投影图给出完整的配对条目方程。 -/
theorem td_zip_of_recode_l {n X Y P f g t a b : M.Domain}
    (pair : M.IsCartesianProduct I P X Y)
    (ff : M.IsSetFunctionFromTo I f P X) (fg : M.IsSetFunctionFromTo I g P Y)
    (read : ∀ p x y, M.mem p P → KPair_d M p x y → Rd_entry_d p x f ∧ Rd_entry_d p y g)
    (fb : M.IsSetFunctionFromTo I b n P) (bt : Fseq_recode_d I f b t) (ba : Fseq_recode_d I g b a) :
    Td_zip_d t a b := by
  intro i p
  constructor
  · intro ip
    obtain_dep ⟨x,_,y,_,pxy⟩ := (pair p).mp (fb.output_mem_of_pairMember ip)
    obtain_dep ⟨px,py⟩ := read p x y (fb.output_mem_of_pairMember ip) pxy
    exact ⟨x,y,(bt.2 i x).mpr ⟨p,ip,px⟩,(ba.2 i y).mpr ⟨p,ip,py⟩,pxy⟩
  · rintro ⟨x,y,ix,iy,pair₀⟩
    obtain_dep ⟨q,iq,qx⟩ := (bt.2 i x).mp ix
    obtain_dep ⟨s,is,sy⟩ := (ba.2 i y).mp iy
    have eq := fb.1.2 i s q is iq
    obtain_dep ⟨u,_,v,_,pair₁⟩ := (pair q).mp (fb.output_mem_of_pairMember iq)
    obtain_dep ⟨qu,qv⟩ := read q u v (fb.output_mem_of_pairMember iq) pair₁
    have xu := ff.1.2 q u x qu qx
    have vy := fg.1.2 q v y qv (eq ▸ sy)
    exact kpair_unique_l M Z.1 (vy ▸ xu ▸ pair₁) pair₀ ▸ iq

/-- 同长两列的实际配对，与分量投影使用同一有序对解释。 -/
theorem td_zip_exists_l {n X Y P t a : M.Domain}
    (pair : M.IsCartesianProduct I P X Y) (ft : Fn0_d n X t) (fa : Fn0_d n Y a) :
    ∃ b, Fn0_d n P b ∧ Td_zip_d t a b := by
  obtain_dep ⟨f,g,ff,fg,read⟩ := cl_pair_maps_l Z pair
  obtain_dep ⟨b,fb,bt,ba⟩ := cl_pair_word_l Z pair ff fg read ft fa
  exact ⟨b,fn0_of_function_l (ZF.modelsKP Z) fb,td_zip_of_recode_l Z pair ff fg read fb bt ba⟩

theorem Td_zip_d.restrict_l {k t a b t' a' b' : M.Domain}
    (p : Td_zip_d t a b) (t₀ : M.IsRestrictionOf I t' t k)
    (a₀ : M.IsRestrictionOf I a' a k) (b₀ : M.IsRestrictionOf I b' b k) :
    Td_zip_d t' a' b' := by
  intro i w
  constructor
  · intro iw
    obtain_dep ⟨ik,iw⟩ := (b₀.2 i w).mp iw
    obtain_dep ⟨x,y,ix,iy,xy⟩ := (p i w).mp iw
    exact ⟨x,y,(t₀.2 i x).mpr ⟨ik,ix⟩,(a₀.2 i y).mpr ⟨ik,iy⟩,xy⟩
  · rintro ⟨x,y,ix,iy,xy⟩
    obtain_dep ⟨ik,ix⟩ := (t₀.2 i x).mp ix
    exact (b₀.2 i w).mpr ⟨ik,(p i w).mpr ⟨x,y,ix,((a₀.2 i y).mp iy).2,xy⟩⟩

include Z in
/-- 配对保持两个词的有向前缀包含。 -/
theorem Td_zip_d.subset_l {n X Y P t a b s u v : M.Domain}
    (ft : Fn0_d n X t) (fa : Fn0_d n Y a) (fb : Fn0_d n P b)
    (p : Td_zip_d t a b) (q : Td_zip_d s u v) :
    M.MemberSubset b v ↔ M.MemberSubset t s ∧ M.MemberSubset a u := by
  let kp := ZF.modelsKP Z
  have push {x y i a : M.Domain} (sub : M.MemberSubset x y) (ia : Rd_entry_d i a x) : Rd_entry_d i a y :=
    ia.elim fun r h => ⟨r,h.1,sub r h.2⟩
  constructor
  · intro bv
    constructor
    · intro w hw
      obtain_dep ⟨i,hi,x,hx,iw⟩ := ft.1 w hw
      obtain_dep ⟨y,_,iy⟩ := fa.2.1 i hi
      obtain_dep ⟨z,pxy⟩ := (I).total x y
      have zv := push bv ((p i z).mpr ⟨x,y,⟨w,iw,hw⟩,iy,pxy⟩)
      obtain_dep ⟨x',y',ix',iy',p'⟩ := (q i z).mp zv
      obtain rfl := (kpair_injective_l M pxy p').1
      obtain_dep ⟨w',pw',ww'⟩ := ix'
      exact kpair_unique_l M Z.1 pw' iw ▸ ww'
    · intro w hw
      obtain_dep ⟨i,hi,y,hy,iw⟩ := fa.1 w hw
      obtain_dep ⟨x,_,ix⟩ := ft.2.1 i hi
      obtain_dep ⟨z,pxy⟩ := (I).total x y
      have zv := push bv ((p i z).mpr ⟨x,y,ix,⟨w,iw,hw⟩,pxy⟩)
      obtain_dep ⟨x',y',ix',iy',p'⟩ := (q i z).mp zv
      obtain rfl := (kpair_injective_l M pxy p').2
      obtain_dep ⟨w',pw',ww'⟩ := iy'
      exact kpair_unique_l M Z.1 pw' iw ▸ ww'
  · rintro ⟨ts,au⟩ r hr
    obtain_dep ⟨i,_,z,_,pr⟩ := fb.1 r hr
    obtain_dep ⟨x,y,ix,iy,pxy⟩ := (p i z).mp ⟨r,pr,hr⟩
    obtain_dep ⟨r',pr',hr'⟩ := (q i z).mpr ⟨x,y,push ts ix,push au iy,pxy⟩
    exact kpair_unique_l M Z.1 pr' pr ▸ hr'

set_predicate Td_tag_map_d / td_tag_map_m (t n P X Y f) in M :=
  ⟪(∀ a b, rd_entry0_sat_l(a,b,f) ↔ a ∈ X ∧ Fn0_d(n,P,b) ∧ Td_zip_d(t,a,b)) ∧ Fn0_d(X,Y,f)⟫

/-- 固定有限标签以后，支撑词到标记支撑词的整张图是实际集合。 -/
theorem td_tag_map_l {n A B P X Y t : M.Domain}
    (pair : M.IsCartesianProduct I P A B) (tag : Fn0_d n A t)
    (words : M.IsFunctionSpace I X n B) (words' : M.IsFunctionSpace I Y n P) :
    ∃ f, Td_tag_map_d t n P X Y f := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [P,n,t].get i,fun _ => t⟩
  let φ : BinarySchema 3 := {code := closedₛ (.conj (fn0_m (.bound 3) (.bound 2) .newest)
    (td_zip_m (.bound 4) (.bound 1) .newest))}
  have sat a b : φ.denote ρ a b ↔ Fn0_d n P b ∧ Td_zip_d t a b := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,td_zip_sat_l Z.1]
    rfl
  obtain_dep ⟨f,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := Y)
    (fun a ha => by
      obtain_dep ⟨b,hb,h⟩ := td_zip_exists_l Z pair tag (fn0_of_function_l kp ((words a).mp ha))
      exact ⟨b,(sat a b).mpr ⟨hb,h⟩⟩)
    (fun a ha b c hb hc => by
      obtain_dep ⟨fb,ab⟩ := (sat a b).mp hb
      obtain_dep ⟨fc,ac⟩ := (sat a c).mp hc
      exact (fn0_function_l kp fb).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l kp fc).1.1
        (fun i x => (ab i x).trans (ac i x).symm))
    (fun a b _ hb => (words' b).mpr (fn0_function_l kp ((sat a b).mp hb).1))
  exact ⟨f,fun a b => (read a b).trans (and_congr_right fun _ => sat a b),fn0_of_function_l kp ff⟩

/-- 标签相容时，带标签的前缀逆像和未标记的前缀逆像交换。 -/
theorem Td_tag_map_d.project_l
    {n m A B P t s X X' Y Y' f g U U' V V' : M.Domain}
    (ft : Fn0_d n A t) (fs : Fn0_d m A s) (ts : M.MemberSubset t s)
    (words : M.IsFunctionSpace I X n B) (late : M.IsFunctionSpace I X' m B)
    (tagged : M.IsFunctionSpace I Y n P) (tagged' : M.IsFunctionSpace I Y' m P)
    (a : Td_tag_map_d t n P X Y f) (b : Td_tag_map_d s m P X' Y' g)
    (p : Ed_push_d X Y U f V) (q : Ed_push_d X' Y' U' g V')
    (project : ∀ A, M.MemberSubset A X → ∃ B₀,
      (∀ x, M.mem x B₀ ↔ M.mem x X' ∧ ∃ r, M.mem r A ∧ M.MemberSubset r x) ∧
      (M.mem A U ↔ M.mem B₀ U')) :
    ∀ D, M.MemberSubset D Y → ∃ E,
      (∀ y, M.mem y E ↔ M.mem y Y' ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y) ∧
      (M.mem D V ↔ M.mem E V') := by
  let kp := ZF.modelsKP Z
  intro D dY
  obtain_dep ⟨C,pull⟩ := ed_pull_l Z X f D
  obtain_dep ⟨B₀,law,forward⟩ := project C (fun x hx => ((pull x).mp hx).1)
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let ψ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (Formula.subset .newest (.bound 1))}
  obtain_dep ⟨E,sep⟩ := ZF.separation_exists_d Z ψ ρ Y'
  have read y : M.mem y E ↔ M.mem y Y' ∧ ∃ r, M.mem r D ∧ M.MemberSubset r y := by
    apply (sep y).trans
    simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff]
    rfl
  have nm : M.MemberSubset n m := fun i hi => by
    obtain_dep ⟨x,_,ix⟩ := ft.2.1 i hi
    exact (fs.bound_l (ix.elim fun z hz => ⟨z,hz.1,ts z hz.2⟩)).1
  have right : FilterZF.Pull_d X' g E B₀ := by
    intro x
    rw [law x]
    apply and_congr_right
    intro hx
    have fx := (late x).mp hx
    constructor
    · rintro ⟨r,hr,rx⟩
      obtain_dep ⟨u,_,ru⟩ := b.2.2.1 x hx
      obtain_dep ⟨y,dy,ry⟩ := (pull r).mp hr |>.2
      have fy := (words r).mp ((pull r).mp hr).1
      have uy := ((Td_zip_d.subset_l Z ft (fn0_of_function_l kp fy)
        ((a.1 r y).mp ry).2.1 ((a.1 r y).mp ry).2.2 ((b.1 x u).mp ru).2.2).mpr ⟨ts,rx⟩)
      exact ⟨u,(read u).mpr ⟨(tagged' u).mpr (fn0_function_l kp ((b.1 x u).mp ru).2.1),y,dy,uy⟩,ru⟩
    · rintro ⟨u,ue,xu⟩
      obtain_dep ⟨_,y,yD,yu⟩ := (read u).mp ue
      obtain_dep ⟨r,rx⟩ := ZF.exists_restriction Z I x n
      have fr := rx.isSetFunctionFromTo fx nm
      have rX := (words r).mpr fr
      obtain_dep ⟨v,_,rv⟩ := a.2.2.1 r rX
      obtain_dep ⟨_,fv,zv⟩ := (a.1 r v).mp rv
      have vz := (Td_zip_d.subset_l Z ft (fn0_of_function_l kp fr) fv zv ((b.1 x u).mp xu).2.2).mpr
        ⟨ts,(ds_restrict_iff_l I fr fx.1).mp rx⟩
      have fy := (tagged y).mp (dY y yD)
      have fu := (tagged' u).mp ((read u).mp ue).1
      have eq := ((ds_restrict_iff_l I (fn0_function_l kp fv) fu.1).mpr vz).eq Z.1
        ((ds_restrict_iff_l I fy fu.1).mpr yu)
      exact ⟨r,(pull r).mpr ⟨rX,y,yD,eq ▸ rv⟩,(ds_restrict_iff_l I fr fx.1).mp rx⟩
  exact ⟨E,read,(p.member_l Z.1 dY pull).trans (forward.trans
    (q.member_l Z.1 (fun y hy => ((read y).mp hy).1) right).symm)⟩

end YesMetaZFC.SetTheory.LargeCardinal
