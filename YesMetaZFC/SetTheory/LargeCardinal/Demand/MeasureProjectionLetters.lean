import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionTower
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProjection
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 把第二实数坐标放入见证支撑的实际字母重排 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Rq_proj_letter_d / rq_proj_letter_m (ω P C J R u v) in M :=
  ⟪∃ a ∈ ω, ∃ b ∈ ω, ∃ d ∈ ω, ∃ c ∈ P, ∃ s ∈ C, ∃ r ∈ R,
    kpair0_sat_l(s,a,b) ∧ rd_entry0_sat_l(s,d,J) ∧ kpair0_sat_l(u,d,c) ∧
    kpair0_sat_l(r,b,c) ∧ kpair0_sat_l(v,a,r)⟫

theorem rq_proj_letter_delta_l {n} (ω P C J R u v : Term n) :
    (rq_proj_letter_m ω P C J R u v).IsDelta0 := by
  refine .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ ?_
  exact .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

/-- 两个自然数字母的编码与支撑重括号使用同一张实际双射。 -/
structure Rq_proj_letters_d (ω P Q J C R V f : M.Domain) : Prop where
  old : M.IsCartesianProduct I Q ω P
  codes : M.IsCartesianProduct I C ω ω
  digits : M.IsSetBijectionFromTo I J C ω
  support : M.IsCartesianProduct I R ω P
  new : M.IsCartesianProduct I V ω R
  bij : M.IsSetBijectionFromTo I f Q V
  read : ∀ u v, Rd_entry_d u v f ↔ M.mem u Q ∧ Rq_proj_letter_d ω P C J R u v

theorem rq_proj_letters_l {ω P Q J : M.Domain}
    (old : M.IsCartesianProduct I Q ω P) (Jω : Npair_d I ω J) :
    ∃ C R V f, Rq_proj_letters_d Z ω P Q J C R V f := by
  obtain_dep ⟨C,codes,digits⟩ := Jω
  obtain_dep ⟨R,support⟩ := ZF.exists_cartesianProduct Z I ω P
  obtain_dep ⟨V,new⟩ := ZF.exists_cartesianProduct Z I ω R
  let ρ : Env M 5 := ⟨fun i => [R,J,C,P,ω].get i,fun _ => ω⟩
  let φ : BinarySchema 5 := {
    code := closedₛ rq_proj_letter_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat u v : φ.denote ρ u v ↔ Rq_proj_letter_d ω P C J R u v := readₛ rq_proj_letter_sat_l Z.1 ..
  have decode {u v} (h : Rq_proj_letter_d ω P C J R u v) :
      ∃ a b c d s r, M.mem a ω ∧ M.mem b ω ∧ M.mem c P ∧ KPair_d M s a b ∧ Rd_entry_d s d J ∧
        KPair_d M u d c ∧ KPair_d M r b c ∧ KPair_d M v a r := by
    obtain_dep ⟨a,aw,b,bw,d,_,c,cp,s,_,r,_,ab,sd,dc,bc,ar⟩ := h
    exact_pack ⟨a,b,c,d,s,r,aw,bw,cp,ab,sd,dc,bc,ar⟩
  have build {u v a b c d s r} (aw : M.mem a ω) (bw : M.mem b ω) (cp : M.mem c P)
      (ab : KPair_d M s a b) (sd : Rd_entry_d s d J) (dc : KPair_d M u d c)
      (bc : KPair_d M r b c) (ar : KPair_d M v a r) : Rq_proj_letter_d ω P C J R u v :=
    ⟨a,aw,b,bw,d,digits.1.1.output_mem_of_pairMember sd,c,cp,s,(codes s).mpr ⟨a,aw,b,bw,ab⟩,
      r,(support r).mpr ⟨b,bw,c,cp,bc⟩,ab,sd,dc,bc,ar⟩
  obtain_dep ⟨f,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := Q) (target := V)
    (fun u h => by
      obtain_dep ⟨d,dw,c,cp,dc⟩ := (old u).mp h
      obtain_dep ⟨s,sC,sd⟩ := digits.2 d dw
      obtain_dep ⟨a,aw,b,bw,ab⟩ := (codes s).mp sC
      obtain_dep ⟨r,bc⟩ := (I).total b c
      obtain_dep ⟨v,ar⟩ := (I).total a r
      exact ⟨v,(sat u v).mpr (build aw bw cp ab sd dc bc ar)⟩)
    (fun u _ v w hv hw => by
      obtain_dep ⟨a,b,c,d,s,r,_,_,_,ab,sd,dc,bc,ar⟩ := decode ((sat u v).mp hv)
      obtain_dep ⟨a',b',c',d',s',r',_,_,_,ab',sd',dc',bc',ar'⟩ := decode ((sat u w).mp hw)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M dc dc'
      obtain rfl := digits.1.2 s s' d sd sd'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab ab'
      exact kpair_unique_l M Z.1 ar ((kpair_unique_l M Z.1 bc' bc) ▸ ar'))
    (fun u v _ h => by
      obtain_dep ⟨a,b,c,d,s,r,aw,bw,cp,_,_,_,bc,ar⟩ := decode ((sat u v).mp h)
      exact (new v).mpr ⟨a,aw,r,(support r).mpr ⟨b,bw,c,cp,bc⟩,ar⟩)
  have edges u v := (read u v).trans (and_congr_right fun _ => sat u v)
  have inj : M.IsSetInjective I f := by
    intro u u' v uv u'v
    obtain_dep ⟨a,b,c,d,s,r,_,_,_,ab,sd,dc,bc,ar⟩ := decode ((edges u v).mp uv).2
    obtain_dep ⟨a',b',c',d',s',r',_,_,_,ab',sd',dc',bc',ar'⟩ := decode ((edges u' v).mp u'v).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ar ar'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bc bc'
    obtain rfl := kpair_unique_l M Z.1 ab ab'
    obtain rfl := digits.1.1.1.2 s d d' sd sd'
    exact kpair_unique_l M Z.1 dc dc'
  have sur : M.IsSetSurjectiveOnto I f Q V := by
    intro v vV
    obtain_dep ⟨a,aw,r,rR,ar⟩ := (new v).mp vV
    obtain_dep ⟨b,bw,c,cp,bc⟩ := (support r).mp rR
    obtain_dep ⟨s,ab⟩ := (I).total a b
    obtain_dep ⟨d,dw,sd⟩ := digits.1.1.2.2 s ((codes s).mpr ⟨a,aw,b,bw,ab⟩)
    obtain_dep ⟨u,dc⟩ := (I).total d c
    have uQ := (old u).mpr ⟨d,dw,c,cp,dc⟩
    exact ⟨u,uQ,(edges u v).mpr ⟨uQ,build aw bw cp ab sd dc bc ar⟩⟩
  exact_pack ⟨C,R,V,f,old,codes,digits,support,new,⟨⟨fn,inj⟩,sur⟩,edges⟩

theorem Rq_proj_letters_d.zip_l {ω P Q J C R V f n x y d c u r v : M.Domain}
    (h : Rq_proj_letters_d Z ω P Q J C R V f) (fu : Fn0_d n Q u)
    (fx : Fn0_d n ω x) (fy : Fn0_d n ω y) (fc : Fn0_d n P c)
    (pair : Rp_d I J x y d) (old : Td_zip_d d c u) (tag : Td_zip_d y c r)
    (rec : Fseq_recode_d I f u v) : Td_zip_d x r v := by
  intro i q
  constructor
  · intro iq
    obtain_dep ⟨p,ip,pq⟩ := (rec.2 i q).mp iq
    obtain_dep ⟨_,a,_,b,_,e,_,c₀,_,s,_,r₀,_,ab,se,ec,bc,ar⟩ := (h.read p q).mp pq
    obtain_dep ⟨e',c',ie,ic,ec'⟩ := (old i p).mp ip
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ec ec'
    obtain_dep ⟨a',b',ia,ib,ab'⟩ := (pair.2 i e).mp ie
    obtain_dep ⟨s',as,ss⟩ := ab'
    obtain rfl := h.digits.1.2 s s' e se ss
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab as
    exact ⟨a,r₀,ia,(tag i r₀).mpr ⟨b,c₀,ib,ic,bc⟩,ar⟩
  · rintro ⟨a,r₀,ia,ir,ar⟩
    obtain_dep ⟨b,c₀,ib,ic,bc⟩ := (tag i r₀).mp ir
    obtain_dep ⟨s,ab⟩ := (I).total a b
    have aw := (fx.bound_l ia).2
    have bw := (fy.bound_l ib).2
    have cp := (fc.bound_l ic).2
    have sc := (h.codes s).mpr ⟨a,aw,b,bw,ab⟩
    obtain_dep ⟨e,ew,se⟩ := h.digits.1.1.2.2 s sc
    obtain_dep ⟨p,ec⟩ := (I).total e c₀
    have ip := (old i p).mpr ⟨e,c₀,(pair.2 i e).mpr ⟨a,b,ia,ib,s,ab,se⟩,ic,ec⟩
    exact (rec.2 i q).mpr ⟨p,ip,(h.read p q).mpr ⟨(fu.bound_l ip).2,a,aw,b,bw,e,ew,c₀,cp,s,sc,
      r₀,(h.support r₀).mpr ⟨b,bw,c₀,cp,bc⟩,ab,se,ec,bc,ar⟩⟩

/-- 只用旧成员的满像即可运输这张有限字母重排图。 -/
theorem Rq_proj_letters_d.image_l {N : Structure.{v}} (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)
    {ω P Q J C R V f : M.Domain} (h : Rq_proj_letters_d Z ω P Q J C R V f) :
    Rq_proj_letters_d ZN (e ω) (e P) (e Q) (e J) (e C) (e R) (e V) (e f) := by
  let H := ZF.modelsKP ZN
  let JN := kp_pair_l H
  have em {x y} := image_member_l e ei ef (a := x) (b := y)
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) ZN.1
  have product {F X Y} (p : M.IsCartesianProduct I F X Y) : N.IsCartesianProduct JN (e F) (e X) (e Y) :=
    image_product_l (hEN := ZN.1) (hPN := KP.exists_pair H) e ei ef p
  have bij {F X Y} (g : M.IsSetBijectionFromTo I F X Y) : N.IsSetBijectionFromTo JN (e F) (e X) (e Y) := by
    refine ⟨image_injection_l (hEN := ZN.1) (hPN := KP.exists_pair H) e ei ef g.1,fun p hp => ?_⟩
    obtain ⟨y,hy,rfl⟩ := (ef Y p).mp hp
    obtain_dep ⟨x,hx,xy⟩ := g.2 y hy
    exact ⟨e x,em.mpr hx,(entry x y F).mp xy⟩
  have new := product h.new
  have seq := bij h.bij
  have truth (x y : M.Domain) :
      Rq_proj_letter_d ω P C J R x y ↔ Rq_proj_letter_d (e ω) (e P) (e C) (e J) (e R) (e x) (e y) := by
    let ρ : Env M 7 := ⟨fun i => [ω,P,C,J,R,x,y].get i,fun _ => x⟩
    let φ := rq_proj_letter_m (.bound (0 : Fin 7)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    exact (rq_proj_letter_sat_l Z.1 ρ ..).symm.trans
      ((delta0_image_l e ei ef (rq_proj_letter_delta_l ..) ρ (φ := φ)).trans
        (rq_proj_letter_sat_l ZN.1 (image_env_l e ρ) ..))
  refine_pack ⟨product h.old,product h.codes,bij h.digits,product h.support,new,seq,fun u v => ⟨?_,?_⟩⟩
  · intro uv
    obtain ⟨x,xQ,rfl⟩ := (ef Q u).mp (seq.1.1.input_mem_of_pairMember uv)
    obtain ⟨y,_,rfl⟩ := (ef V v).mp (seq.1.1.output_mem_of_pairMember uv)
    exact ⟨em.mpr xQ,(truth x y).mp ((h.read x y).mp ((entry x y f).mpr uv)).2⟩
  · rintro ⟨uQ,hv⟩
    obtain ⟨x,xQ,rfl⟩ := (ef Q u).mp uQ
    have yV : N.mem v (e V) := by
      obtain_dep ⟨a,aw,b,bw,d,dw,c,cp,s,sC,r,rR,p₁,p₂,p₃,p₄,p₅⟩ := hv
      exact (new v).mpr ⟨a,aw,r,rR,p₅⟩
    obtain ⟨y,_,rfl⟩ := (ef V v).mp yV
    exact (entry x y f).mp ((h.read x y).mpr ⟨xQ,(truth x y).mpr hv⟩)

end YesMetaZFC.SetTheory.LargeCardinal
