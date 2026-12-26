import YesMetaZFC.Model.Forcing.Names.BaireReading
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.Model.Forcing.Ground.TreeShift
open scoped YesMetaZFC.Tactic.Slim

/-! # 从滤子的同步有限判定读出实际投影

树上任意两个被接受的近似在公共坐标上一致，而且每个长度都有
一个被接受的近似。取它们的并即可，无须选取整列近似。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Tr_agree_d / tr_agree_m (s t) in M :=
  ⟪∀ i y z, Rd_entry_d(i,y,s) → Rd_entry_d(i,z,t) → esp_eq(y,z)⟫

set_predicate Tr_left_d / tr_left_m (s t) in M :=
  ⟪∀ i a, Rd_entry_d(i,a,s) → ∃ z b, Rd_entry_d(i,z,t) ∧ KPair_d(z,a,b)⟫

/-- 任意高度穷尽且坐标相容的节点族都有唯一的并分支。 -/
theoremₛ tr_branch_union_l {ω Y F T K} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Y F) (tree : Tree_d F T) (nodes : M.MemberSubset K T)
    (long : ∀ n, M.mem n ω → ∃ t, M.mem t K ∧ Fn0_d n Y t)
    (agree : ∀ s t, M.mem s K → M.mem t K → Tr_agree_d s t) :
    ∃ f, M.IsSetFunctionFromTo I f ω Y ∧ Branch_d F T f ∧
      ∀ t, M.mem t K → M.MemberSubset t f := by
  let kp := ZF.modelsKP hZF
  letₛ f := ⟪⋃K⟫ with un
  have sub (t) (ht : M.mem t K) : M.MemberSubset t f := fun p hp => (un p).mpr ⟨t,ht,hp⟩
  have edge i y : Rd_entry_d i y f ↔ ∃ t, M.mem t K ∧ Rd_entry_d i y t := by
    constructor
    · rintro ⟨p,pp,hp⟩
      obtain ⟨t,ht,pt⟩ := (un p).mp hp
      exact ⟨t,ht,p,pp,pt⟩
    · rintro ⟨t,ht,p,pp,hp⟩
      exact ⟨p,pp,sub t ht p hp⟩
  have fn : Fn0_d ω Y f := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨t,ht,pt⟩ := (un p).mp hp
      obtain ⟨n,hn,ft⟩ := (space t).mp (tree.1 t (nodes t ht))
      obtain ⟨i,hi,v,hv,pp⟩ := (fn0_of_function_l kp ft).1 p pt
      exact ⟨i,hw.transitive kp n hn i hi,v,hv,pp⟩
    · intro i hi
      obtain ⟨m,succ,hm⟩ := hw.1.2 i hi
      obtain ⟨t,ht,ft⟩ := long m hm
      obtain ⟨y,hy,iy⟩ := ft.2.1 i succ.predecessor_mem
      exact ⟨y,hy,(edge i y).mpr ⟨t,ht,iy⟩⟩
    · intro i _ y _ z _ iy iz
      obtain ⟨s,hs,sy⟩ := (edge i y).mp iy
      obtain ⟨t,ht,tz⟩ := (edge i z).mp iz
      exact agree s t hs ht i y z sy tz
  have cofinal : Tg_cofinal_branch_d hZF ω Y T f := by
    refine ⟨fn,fun n hn => ?_⟩
    obtain ⟨m,succ,hm⟩ := hw.1.2 n hn
    obtain ⟨t,ht,ft⟩ := long m hm
    have ft' := fn0_function_l kp ft
    exact ⟨m,t,succ.predecessor_mem,hm,nodes t ht,⟨ft'.1,ft'.2.1⟩,sub t ht⟩
  exact ⟨f,fn0_function_l kp fn,(cofinal.branch_l hZF hw space tree).2,sub⟩

theoremₛ tr_branch_left_l {ω Y F T K x} (hw : M.IsOmega ω) (space : Fseq_space_d I ω Y F)
    (tree : Tree_d F T) (real : Fn0_d ω ω x) (nodes : M.MemberSubset K T)
    (long : ∀ n, M.mem n ω → ∃ t s, M.mem t K ∧ Fn0_d n Y t ∧
      Fn0_d n ω s ∧ M.MemberSubset s x ∧ Tr_left_d s t)
    (agree : ∀ s t, M.mem s K → M.mem t K → Tr_agree_d s t) :
    Tp_projection_d I ω ω Y F T x := by
  obtain ⟨f,fn,branch,sub⟩ := tr_branch_union_l hZF hw space tree nodes (fun n hn => by
    obtain ⟨t,_,ht,ft,_⟩ := long n hn
    exact ⟨t,ht,ft⟩) agree
  have fx := fn0_function_l (ZF.modelsKP hZF) real
  have left i a (ia : Rd_entry_d i a x) : ∃ z b, Rd_entry_d i z f ∧ KPair_d M z a b := by
    obtain ⟨m,succ,hm⟩ := hw.1.2 i (real.bound_l ia).1
    obtain ⟨t,s,ht,_,fs,sx,proj⟩ := long m hm
    obtain ⟨d,_,p,pd,hp⟩ := fs.2.1 i succ.predecessor_mem
    have eq := fx.1.2 i a d ia ⟨p,pd,sx p hp⟩
    subst d
    obtain ⟨z,b,⟨r,pr,hr⟩,pair⟩ := proj i a ⟨p,pd,hp⟩
    exact ⟨z,b,⟨r,pr,sub t ht r hr⟩,pair⟩
  refine ⟨f,fn,branch,fx,fun i a => ⟨left i a,?_⟩⟩
  rintro ⟨z,b,iz,pair⟩
  obtain ⟨d,_,id⟩ := fx.2.2 i (fn.input_mem_of_pairMember iz)
  obtain ⟨z',_,iz',pair'⟩ := left i d id
  have eq := fn.1.2 i z z' iz iz'
  subst z'
  exact (kpair_injective_l M pair' pair).1 ▸ id

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

/-- 泛型避免坏集并逐行满足任务时，原条件以下已有一处可以同时兑现。
把该处以下的稠密要求扩展成全偏序上的稠密要求。 -/
theoremₛ ul_capture_l {P R ω Bad D p} (O : Cond_order_d M P R P) {G} (gen : Generic_d M P R P G)
    (gp : G p) (avoid : ∀ c, G c → ¬ M.mem c Bad)
    (meet : ∀ n, M.mem n ω → ∃ q, G q ∧ Rd_entry_d n q D) :
    ∃ b E, M.mem b P ∧ Entry_d M b p R ∧
      (∀ d, M.mem d P → Entry_d M d b R → ¬ M.mem d Bad) ∧ Ul_dense_d ω P R E ∧
      ∀ K, Ul_filter_d P R K → M.mem b K → Ul_meets_d ω K E → Ul_meets_d ω K D := by
  letₛ W := ⟪d ∈ P | d ∈ Bad ∨ ∃ i ∈ ω, ∀ r ∈ P, Rd_entry_d(r,d,R) →
    ¬ (∃ q ∈ P, Rd_entry_d(r,q,R) ∧ Rd_entry_d(i,q,D))⟫
  have escape : ∃ b, Below_d M P R P b p ∧ ∀ c, Below_d M P R P c b → ¬ M.mem c W := by
    apply Classical.byContradiction
    intro fail
    have dense : Dense_d M P R P (fun d => M.mem d W) p := by
      intro b hb
      exact Classical.byContradiction fun h => fail ⟨b,hb,fun c hc hw => h ⟨c,hc,hw⟩⟩
    obtain ⟨d,gd,hd⟩ := gen.meets p gp W dense
    rcases ((hW d).mp hd).2 with bad | ⟨i,hi,none⟩
    · exact avoid d gd bad
    obtain ⟨q,gq,iq⟩ := meet i hi
    obtain ⟨r,gr,rd,rq⟩ := gen.directed d q gd gq
    exact none r (gen.proper r gr).1 rd ⟨q,(gen.proper q gq).1,rq,iq⟩
  obtain ⟨b,bp,good⟩ := escape
  have ne {x} (hx : M.mem x P) : x ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hx)
  have clean d (hd : M.mem d P) (db : Entry_d M d b R) := good d ⟨hd,ne hd,db⟩
  letₛ E := ⟪v ∈ (ω × P as Y) | ∃ i ∈ ω, ∃ r ∈ P, KPair_d(v,i,r) ∧
    ((¬ (∃ d ∈ P, Rd_entry_d(d,r,R) ∧ Rd_entry_d(d,b,R))) ∨
      ∃ q ∈ P, Rd_entry_d(r,q,R) ∧ Rd_entry_d(i,q,D))⟫ using I
  have edge i r (hi : M.mem i ω) (hr : M.mem r P) : Rd_entry_d i r E ↔
      (¬ ∃ d, M.mem d P ∧ Entry_d M d r R ∧ Entry_d M d b R) ∨
        ∃ q, M.mem q P ∧ Entry_d M r q R ∧ Rd_entry_d i q D := by
    constructor
    · rintro ⟨v,pair,hv⟩
      obtain ⟨_,i',_,r',_,pair',h⟩ := (hE v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
      exact h
    · intro h
      obtain ⟨v,pair⟩ := (I).total i r
      exact ⟨v,pair,(hE v).mpr ⟨(hY v).mpr ⟨i,hi,r,hr,pair⟩,i,hi,r,hr,pair,h⟩⟩
  refine ⟨b,E,bp.1,bp.2.2,fun d hd db h => clean d hd db ((hW d).mpr ⟨hd,Or.inl h⟩),?_,?_⟩
  · intro i hi t ht
    by_cases cmp : ∃ d, M.mem d P ∧ Entry_d M d t R ∧ Entry_d M d b R
    · obtain ⟨d,hd,dt,db⟩ := cmp
      apply Classical.byContradiction
      intro fail
      refine clean d hd db ((hW d).mpr ⟨hd,Or.inr ⟨i,hi,?_⟩⟩)
      intro r hr rd h
      exact fail ⟨r,hr,O.trans r d t hr hd ht rd dt,(edge i r hi hr).mpr (Or.inr h)⟩
    · exact ⟨t,ht,O.refl _ ht,(edge i t hi ht).mpr (Or.inl cmp)⟩
  · intro K filter hb hit i hi
    obtain ⟨r,hr,ir⟩ := hit i hi
    obtain ⟨d,hd,dr,db⟩ := filter.2.2.2 r hr b hb
    rcases (edge i r hi (filter.1 r hr)).mp ir with neg | ⟨q,hq,rq,iq⟩
    · exact (neg ⟨d,filter.1 d hd,dr,db⟩).elim
    · exact ⟨q,filter.2.2.1 r hr q hq rq,iq⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Tr_tick_d / tr_tick_m (ω Y P R L ν n c t) in M :=
  ⟪Fn0_d(n,Y,t) ∧ Ap_tag_d(P,R,ν,c,t) ∧
    ∃ q ∈ P, ∃ s, Rd_entry_d(c,q,R) ∧ Rd_entry_d(q,s,L) ∧ Fn0_d(n,ω,s) ∧ Tr_left_d(s,t)⟫

/-- 给定泛型所见的同步记录，任意成功解码并满足稠密要求的滤子
都能在原模型中恢复相同一侧的分支。 -/
theoremₛ tr_side_l {P R ω Y F T L ν A p} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω Y F) (tree : Tree_d F T)
    (sound : ∀ x, Tp_projection_d I ω ω Y F T x → M.mem x A)
    (O : Cond_order_d M P R P) {G} (gen : Generic_d M P R P G) (gp : G p) (name : Name_d M P ν)
    (agree : ∀ c, G c → ∀ s t, Ap_tag_d P R ν c s → Ap_tag_d P R ν c t → Tr_agree_d s t)
    (record : ∀ n, M.mem n ω → ∃ c t, G c ∧ M.mem t T ∧ Tr_tick_d ω Y P R L ν n c t) :
    ∃ b, M.mem b P ∧ Entry_d M b p R ∧ Ul_side_d ω A P R L b := by
  letₛ Bad := ⟪c ∈ P | ∃ s t, Ap_tag_d(P,R,ν,c,s) ∧ Ap_tag_d(P,R,ν,c,t) ∧ ¬ Tr_agree_d(s,t)⟫
  letₛ D := ⟪v ∈ (ω × P as C) | ∃ n ∈ ω, ∃ c ∈ P, KPair_d(v,n,c) ∧
    ∃ t ∈ T, Tr_tick_d(ω,Y,P,R,L,ν,n,c,t)⟫ using I
  have avoid c (gc : G c) (hc : M.mem c Bad) : False := by
    obtain ⟨_,s,t,hs,ht,h⟩ := (hBad c).mp hc
    exact h (agree c gc s t hs ht)
  have meet n (hn : M.mem n ω) : ∃ c, G c ∧ Rd_entry_d n c D := by
    obtain ⟨c,t,gc,ht,tick⟩ := record n hn
    have cp := (gen.proper c gc).1
    obtain ⟨v,pair⟩ := (I).total n c
    exact ⟨c,gc,v,pair,(hD v).mpr ⟨(hC v).mpr ⟨n,hn,c,cp,pair⟩,n,hn,c,cp,pair,t,ht,tick⟩⟩
  obtain ⟨b,E,hb,bp,clean,dense,read⟩ := ul_capture_l hZF O gen gp avoid meet
  refine ⟨b,hb,bp,E,dense,?_⟩
  intro H filter bh hit x real labels
  letₛ K := ⟪t ∈ T | ∃ c ∈ H, Ap_tag_d(P,R,ν,c,t)⟫
  apply sound
  refine tr_branch_left_l hZF hw space tree real (fun t ht => ((hK t).mp ht).1) ?_ ?_
  · intro n hn
    obtain ⟨c,hc,v,pair,hv⟩ := read H filter bh hit n hn
    obtain ⟨_,m,_,d,_,pair',t,ht,ft,tag,q,hq,s,cq,qs,fs,proj⟩ := (hD v).mp hv
    obtain ⟨en,ec⟩ := kpair_injective_l M pair' pair
    subst m d
    exact ⟨t,s,(hK t).mpr ⟨ht,c,hc,tag⟩,ft,fs,
      (labels n hn s fs).mpr ⟨q,filter.2.2.1 c hc q hq cq,qs⟩,proj⟩
  · intro s t hs ht
    obtain ⟨_,c,hc,cs⟩ := (hK s).mp hs
    obtain ⟨_,d,hd,dt⟩ := (hK t).mp ht
    obtain ⟨r,hr,rc,rd⟩ := filter.2.2.2 c hc d hd
    obtain ⟨z,hz,zr,zb⟩ := filter.2.2.2 r hr b bh
    have zp := filter.1 z hz
    have lower q (hq : M.mem q H) (rq : Entry_d M r q R) u (tag : Ap_tag_d P R ν q u) :=
      tag.lower_l hZF O name (filter.1 q hq) zp (O.trans z r q zp (filter.1 r hr) (filter.1 q hq) zr rq)
    exact Classical.byContradiction fun bad =>
      clean z zp zb ((hBad z).mpr ⟨zp,s,t,lower c hc rc s cs,lower d hd rd t dt,bad⟩)

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 每个长度都读到目标实数的一段。标签表可以来自更小的秩层。 -/
noncomputable def Tr_samples_d {P R} {G} (j : M.Domain → (extension_l M hZF P R P G).Domain)
    (ω L : M.Domain) (x : (extension_l M hZF P R P G).Domain) : Prop :=
  ∀ n, M.mem n ω → ∃ s p, Fn0_d n ω s ∧ G p ∧ Rd_entry_d p s L ∧
    (extension_l M hZF P R P G).MemberSubset (j s) x

theoremₛ tr_generic_side_l {P R ω Y Γ F T L A p} (hw : M.IsOmega ω)
    (letters : M.IsCartesianProduct I Y ω Γ) (space : Fseq_space_d I ω Y F) (tree : Tree_d F T)
    (sound : ∀ x, Tp_projection_d I ω ω Y F T x → M.mem x A)
    (O : Cond_order_d M P R P) {G} (gen : Generic_d M P R P G) (gp : G p)
    (j : M.Domain → (extension_l M hZF P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (j a)) {x}
    (sample : Tr_samples_d hZF j ω L x)
    (project : Tp_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O hZF gen)))
      (j ω) (j ω) (j Y) (j F) (j T) x) :
    ∃ b, M.mem b P ∧ Entry_d M b p R ∧ Ul_side_d ω A P R L b := by
  let E := extension_l M hZF P R P G
  have hE := preserves_zf_l O hZF gen
  obtain ⟨k,check,jf,ji⟩ := check_map_l O hZF gen gp
  have eq := funext fun a => (gval_check_map_l O hZF gen gp k check a (j a)).mp (ground a)
  subst k
  have we := image_omega_kp_l j ji jf hZF (ZF.modelsKP hE) hw
  have entry := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP hZF)) hE.1
  obtain ⟨v,fv,branch,_,left⟩ := project
  obtain ⟨ν,name,value⟩ := value_name_l v
  have read t := ap_tag_value_l hZF O gen (ground t) value
  apply tr_side_l hZF hw space tree sound O gen gp name
  · intro c gc s t cs ct i a b ia ib
    have lift r (cr : Ap_tag_d P R ν c r) d (id : Rd_entry_d i d r) : Entry_d E (j i) (j d) v := by
      obtain ⟨z,pair,hz⟩ := (entry i d r).mp id
      exact ⟨z,pair,(read r).mp ⟨c,gc,cr⟩ z hz⟩
    exact ji (fv.1.2 _ _ _ (lift s cs a ia) (lift t ct b ib))
  · intro n hn
    obtain ⟨s,q,fs,gq,qs,sx⟩ := sample n hn
    obtain ⟨t,ft,cut⟩ := ground_prefix_l hZF hE j ji jf hw we fv hn
    have tv : E.MemberSubset (j t) v := by
      intro z hz
      obtain ⟨a,b,pair⟩ := cut.1 z hz
      obtain ⟨w,pw,hw'⟩ := ((cut.2 a b).mp ⟨z,pair,hz⟩).2
      exact kpair_unique_l E hE.1 pw pair ▸ hw'
    have ht := (image_member_l j ji jf).mp (branch (j t)
      ((image_member_l j ji jf).mpr ((space t).mpr ⟨n,hn,ft⟩)) tv)
    obtain ⟨b,gb,bt⟩ := (read t).mpr tv
    obtain ⟨c,gc,cb,cq⟩ := gen.directed b q gb gq
    refine ⟨c,t,gc,ht,fn0_of_function_l (ZF.modelsKP hZF) ft,
      bt.lower_l hZF O name (gen.proper b gb).1 (gen.proper c gc).1 cb,
      q,(gen.proper q gq).1,s,cq,qs,fs,?_⟩
    intro i a ia
    obtain ⟨r,pr,hr⟩ := (entry i a s).mp ia
    obtain ⟨z,b,iz,pair⟩ := (left (j i) (j a)).mp ⟨r,pr,sx _ hr⟩
    obtain ⟨y,hy,rfl⟩ := (jf Y z).mp (fv.output_mem_of_pairMember iz)
    obtain ⟨u,_,d,_,py⟩ := (letters y).mp hy
    have eu := ji (kpair_injective_l E (image_kpair_l j jf py) pair).1
    subst u
    exact ⟨y,d,(entry i y t).mpr ((cut.2 _ _).mpr
      ⟨(image_member_l j ji jf).mpr (fs.bound_l ia).1,iz⟩),py⟩

end YesMetaZFC.SetTheory.LargeCardinal
