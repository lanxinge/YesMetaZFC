import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleArchive
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity

/-! # 真实 Ulam 调度历史的末端非平稳理想 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 对同一实际全长历史，正集命中平稳片与临界点 club 的交，零集避开 club 的尾段。
    末端理想逐项等于背景非平稳理想在该传递末模型上的迹。 -/
theorem co_history_terminal_ns_l {ω Ω α T Q G z c₀ X₀ R₀ κ₀ J₀ H E S L NS : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (reg : M.IsRegularCardinal I Ω) (Ωα : M.mem Ω α) (ns : Ns_ideal_d Ω NS)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c₀ Q) (root : Smem_d I c₀ X₀ R₀)
    (tr₀ : M.TransitiveSet X₀) (κX : M.mem κ₀ X₀) (oκ : M.IsOrdinal κ₀) (JX : M.mem J₀ X₀)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R₀) root.1.2.1) ⟨κ₀,κX⟩ ⟨J₀,JX⟩)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (count : ∀ i c X R, M.mem i Ω → Rd_entry_d i c Q → Smem_d I c X R → M.CardinalLessOrEqual I X ω)
    (enum : ∀ i c X R, M.mem i Ω → Rd_entry_d i c Q → Smem_d I c X R →
      ∃ e, Rd_entry_d i e E ∧ M.IsSetFunctionFromTo I e ω X ∧ M.IsRangeOf I X e)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (schedule : Co_scheduled_d Z α Q G z κ₀ J₀ H E S)
    (product : M.IsCartesianProduct I L Ω ω) (sf : M.IsDomainOf I L S)
    (stationary : ∀ t C, Rd_entry_d t C S → Oc_stationary_d Ω C) :
    ∃ d Y W r J C, Rd_entry_d Ω d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y W ∧
      It_map_d G z Ω r ∧ Rd_entry_d κ₀ Ω r ∧ Rd_entry_d J₀ J r ∧ Oc_club_d Ω C ∧
      ∀ B, M.mem B J ↔ M.mem B Y ∧ M.mem B NS := by
  classical
  have lim := reg.isLimitOrdinal
  have inside := diag.order.ordinal.transitive Ω Ωα
  have geom i j f p a b (sj : M.SuccessorOf j i) (ijf : It_map_d G i j f) (zip : It_map_d G z i p)
      (ka : Rd_entry_d κ₀ a p) (ab : Rd_entry_d a b f) : M.mem a b ∧ ∀ x, M.mem x a → Rd_entry_d x x f := by
    obtain ⟨iα,jα⟩ := diag.order.bound i j (diag.map_bound_l Z ijf)
    obtain_dep ⟨c,X,R,ic,_,si⟩ := stage i iα
    obtain_dep ⟨d,Y,W,jd,_,tj⟩ := stage j jα
    have jp := diag.elementary z i p c₀ X₀ R₀ c X R zip zc ic root.1 si.1
    obtain_dep ⟨J,_,jJ⟩ := jp.1.1.2.2 J₀ JX
    obtain_dep ⟨U,b',_,ab',lt,fix,_,_⟩ := schedule j i jα sj p a J c X R f zip ka jJ ic si ijf
    have eq := (diag.elementary i j f c X R d Y W ijf ic jd si.1 tj.1).1.1.1.2 a b' b ab' ab
    exact ⟨eq ▸ lt,fix⟩
  obtain_dep ⟨F,K,C,r,cut,rng,club,cof,_,read,zr,kΩ,fixed⟩ :=
    co_history_omega_height_l Z hw hΩ lim Ωα diag linear zero zc root tr₀ κX oκ stage count limits geom
  obtain_dep ⟨d,Y,W,Ωd,yt,endRow⟩ := stage Ω Ωα
  have endMap := diag.elementary z Ω r c₀ X₀ R₀ d Y W zr zc Ωd root.1 endRow.1
  obtain_dep ⟨J,JY,jJ⟩ := endMap.1.1.2.2 J₀ JX
  have terminalIdeal := il_native_ideal_image_l Z hw root.1 endRow.1 endMap kΩ jJ ideal
  have subset {B} (BJ : M.mem B J) : M.MemberSubset B Ω := by
    have BY := yt J JY B BJ
    intro x xB
    exact ((endRow.2 x Ω).mp (terminalIdeal.1.1 ⟨B,BY⟩
      ((endRow.2 B J).mpr ⟨BY,JY,BJ⟩) ⟨x,yt B BY x xB⟩ ((endRow.2 x B).mpr ⟨yt B BY x xB,BY,xB⟩))).2.2
  have dom := cof.isIncreasing.1.1.2.2
  have above {i j a b} (iΩ : M.mem i Ω) (jΩ : M.mem j Ω)
      (ia : Rd_entry_d i a K) (jb : Rd_entry_d j b K) (ab : M.mem a b) : M.mem i j := by
    rcases lim.1.wellOrder.linear.compare i iΩ j jΩ with eq | lt | gt
    · have e := Z.1.eq_of_same_members i j eq
      have q := cof.isIncreasing.1.1.2.1.2 j a b (e ▸ ia) jb
      exact (KP.mem_irrefl_d kp b (q ▸ ab)).elim
    · exact lt
    · have ba := cof.isIncreasing.2 j jΩ i iΩ gt b a jb ia
      exact (KP.mem_irrefl_d kp a ((lim.1.mem (cof.value_mem iΩ ia)).transitive b ba a ab)).elim
  have trace {B i c X R A f ξ a : M.Domain}
      (iΩ : M.mem i Ω) (ic : Rd_entry_d i c Q) (src : Smem_d I c X R) (AX : M.mem A X)
      (if' : It_map_d G i Ω f) (AB : Rd_entry_d A B f) (sub : M.MemberSubset B Ω)
      (ξΩ : M.mem ξ Ω) (iξ : M.mem i ξ) (ξa : Rd_entry_d ξ a K) :
      ∃ s A' J' U, It_map_d G i ξ s ∧ Rd_entry_d A A' s ∧ M.MemberSubset A' a ∧
        (M.mem A' J' ↔ M.mem B J) ∧ (M.mem a B ↔ M.mem A' U) ∧ (M.mem A' U → ¬ M.mem A' J') ∧
        ∀ D, Co_seed_request_d S E G ξ a J' D → M.mem D U := by
    have ξα := inside ξ ξΩ
    obtain_dep ⟨e,V,T₁,ξe,vt,mid⟩ := stage ξ ξα
    obtain_dep ⟨_,p,zp,ka⟩ := (read ξ a).mp ((cut.2 ξ a).mp ξa).2
    have rootMid := diag.elementary z ξ p c₀ X₀ R₀ e V T₁ zp zc ξe root.1 mid.1
    obtain_dep ⟨J',_,jJ'⟩ := rootMid.1.1.2.2 J₀ JX
    obtain_dep ⟨s,is⟩ := diag.map_l Z (linear i ξ ξα iξ)
    obtain_dep ⟨A',A'V,AA'⟩ := (diag.elementary i ξ s c X R e V T₁ is ic ξe src.1 mid.1).1.1.2.2 A AX
    obtain ⟨t,ξt⟩ := diag.map_l Z (linear ξ Ω Ωα ξΩ)
    have tail := diag.elementary ξ Ω t e V T₁ d Y W ξt ξe Ωd mid.1 endRow.1
    have follows {x y v} (xy : Rd_entry_d x y p) (xv : Rd_entry_d x v r) : Rd_entry_d y v t := by
      obtain_dep ⟨v',_,yv'⟩ := tail.1.1.2.2 y (rootMid.1.1.output_mem_of_pairMember xy)
      exact (endMap.1.1.1.2 x v' v (diag.comp z ξ Ω p t r zp ξt zr x y v' xy yv') xv) ▸ yv'
    have aΩ := follows ka kΩ
    have J'J := follows jJ' jJ
    obtain_dep ⟨B',_,A'B'⟩ := tail.1.1.2.2 A' A'V
    have eqB := (diag.elementary i Ω f c X R d Y W if' ic Ωd src.1 endRow.1).1.1.1.2 A B' B
      (diag.comp i ξ Ω s t f is ξt if' A A' B' AA' A'B') AB
    have A'B : Rd_entry_d A' B t := eqB ▸ A'B'
    have A'a := (tail.subset_l Z hw vt yt mid endRow A'B aΩ).mpr sub
    obtain_dep ⟨η,oη,sh⟩ := KP.ordinal_successor_l kp (lim.1.mem ξΩ)
    obtain_dep ⟨δ,δΩ,ξδ⟩ := lim.2.2 ξ ξΩ
    have ηΩ := ordinal_down_l kp oη lim.1 (fun x xη => ((sh x).mp xη).elim
      ((lim.1.mem δΩ).transitive ξ ξδ x) (fun eq => (Z.1.eq_of_same_members x ξ eq).symm ▸ ξδ)) δΩ
    have ηα := inside η ηΩ
    obtain ⟨h,ξh⟩ := diag.map_l Z (linear ξ η ηα sh.predecessor_mem)
    obtain_dep ⟨l,Z₁,R₁,ηl,_,next⟩ := stage η ηα
    have seedMap := diag.elementary ξ η h e V T₁ l Z₁ R₁ ξh ξe ηl mid.1 next.1
    obtain_dep ⟨U,b,ηU,ab,lt,_,request,seed⟩ := schedule η ξ ηα sh p a J' e V T₁ h zp ka jJ' ξe mid ξh
    obtain_dep ⟨q,ηq,cert⟩ := steps.2 η ξ ηα sh
    have eU := steps.1.2 η q U ηq ηU
    have succ := cert p a J' e V T₁ l Z₁ R₁ h zp ka jJ' ξe mid.1 ηl next.1 ξh
    obtain_dep ⟨q₁,_,_,_,_,_,_,_,_,_,_,_,positive,_⟩ := succ
    have proper : M.mem A' U → ¬ M.mem A' J' := by
      intro Au Aj
      have Au' : M.mem A' q := eU.symm ▸ Au
      exact ((positive.2.2.1 A' A'V).mp (positive.2.2.2.1 A' Au').1).2
        ((mid.2 A' J').mpr ⟨A'V,rootMid.1.1.output_mem_of_pairMember jJ',Aj⟩)
    obtain_dep ⟨o,zo⟩ := diag.map_l Z (diag.order.root_l Z zero η ηα)
    have ηb := (read η b).mpr ⟨ηα,o,zo,diag.comp z ξ η p h o zp ξh zo κ₀ a b ka ab⟩
    obtain ⟨u,ηu⟩ := diag.map_l Z (linear η Ω Ωα ηΩ)
    have last := diag.elementary η Ω u l Z₁ R₁ d Y W ηu ηl Ωd next.1 endRow.1
    obtain_dep ⟨A'',zA,AA''⟩ := seedMap.1.1.2.2 A' A'V
    obtain_dep ⟨B'',_,AB''⟩ := last.1.1.2.2 A'' zA
    have eq := tail.1.1.1.2 A' B'' B (diag.comp ξ η Ω h u t ξh ηu ξt A' A'' B'' AA'' AB'') A'B
    have mem := last.member_l I Z hw next endRow (fixed η Ω u b a ηu ηb lt) (show Rd_entry_d A'' B u from eq ▸ AB'')
    exact_pack ⟨s,A',J',U,is,AA',A'a,tail.member_l I Z hw mid endRow A'B J'J,
      mem.symm.trans (seed A' A'' A'V A'a AA''),proper,request⟩
  have owner {B} (BY : M.mem B Y) : ∃ i c X R A f, M.mem i Ω ∧ Rd_entry_d i c Q ∧ Smem_d I c X R ∧
      M.mem A X ∧ It_map_d G i Ω f ∧ Rd_entry_d A B f := by
    obtain_dep ⟨i,iΩ,f,A,if',AB⟩ := limits Ω d Y W Ωα lim Ωd endRow.1 B BY
    obtain_dep ⟨c,X,R,ic,_,src⟩ := stage i (inside i iΩ)
    have AX := (diag.elementary i Ω f c X R d Y W if' ic Ωd src.1 endRow.1).1.1.input_mem_of_pairMember AB
    exact_pack ⟨i,c,X,R,A,f,iΩ,ic,src,AX,if',AB⟩
  refine_pack ⟨d,Y,W,r,J,C,Ωd,yt,endRow,zr,kΩ,jJ,club,?_⟩
  intro B
  constructor
  · intro BJ
    have BY := yt J JY B BJ
    obtain_dep ⟨i,c,X,R,A,f,iΩ,ic,src,AX,if',AB⟩ := owner BY
    obtain_dep ⟨a,ia⟩ := (dom i).mp iΩ
    obtain_dep ⟨D,clubD,tail⟩ := oc_tail_club_l kp lim (cof.value_mem iΩ ia)
    obtain_dep ⟨N,clubN,nread⟩ := oc_inter_club_l I Z hw wΩ reg club clubD
    refine ⟨BY,(ns B).mpr ⟨subset BJ,N,clubN,?_⟩⟩
    intro b bB bN
    obtain_dep ⟨bC,bD⟩ := (nread b).mp bN
    obtain ⟨ξ,ξb⟩ := (rng b).mp bC
    have ξΩ := (dom ξ).mpr ⟨b,ξb⟩
    have iξ := above iΩ ξΩ ia ξb ((tail b).mp bD).2
    obtain_dep ⟨_,A',J',U,_,_,_,v,u,proper,_⟩ := trace iΩ ic src AX if' AB (subset BJ) ξΩ iξ ξb
    exact proper (u.mp bB) (v.mpr BJ)
  · rintro ⟨BY,BNS⟩
    apply Classical.byContradiction
    intro BJ
    have sub := ((ns B).mp BNS).1
    obtain_dep ⟨i,c,X,R,A,f,iΩ,ic,src,AX,if',AB⟩ := owner BY
    obtain_dep ⟨e,ie,ef,er⟩ := enum i c X R iΩ ic src
    obtain_dep ⟨n,nA⟩ := (er A).mp AX
    have nw := ef.input_mem_of_pairMember nA
    obtain_dep ⟨t,tn⟩ := (I).total i n
    obtain_dep ⟨D,tD⟩ := (sf t).mp ((product t).mpr ⟨i,iΩ,n,nw,tn⟩)
    obtain_dep ⟨a,ia⟩ := (dom i).mp iΩ
    obtain_dep ⟨J₁,club₁,tail⟩ := oc_tail_club_l kp lim (cof.value_mem iΩ ia)
    obtain_dep ⟨C₁,clubC₁,read₁⟩ := oc_inter_club_l I Z hw wΩ reg club club₁
    have st : Oc_stationary_d Ω B := by
      refine ⟨sub,fun N clubN => ?_⟩
      obtain_dep ⟨C₂,clubC₂,read₂⟩ := oc_inter_club_l I Z hw wΩ reg clubC₁ clubN
      obtain_dep ⟨b,bD,bC₂⟩ := (stationary t D tD).2 C₂ clubC₂
      obtain ⟨bC₁,bN⟩ := (read₂ b).mp bC₂
      obtain ⟨bC,b₁⟩ := (read₁ b).mp bC₁
      obtain ⟨ξ,ξb⟩ := (rng b).mp bC
      have ξΩ := (dom ξ).mpr ⟨b,ξb⟩
      have iξ := above iΩ ξΩ ia ξb ((tail b).mp b₁).2
      obtain_dep ⟨g,A',K,U,ig,AA',sub',v,u,_,request⟩ := trace iΩ ic src AX if' AB sub ξΩ iξ ξb
      have A'K : ¬ M.mem A' K := fun ak => BJ (v.mp ak)
      exact ⟨b,u.mpr (request A' ⟨sub',A'K,i,n,t,D,e,A,g,tn,tD,bD,ie,nA,ig,AA'⟩),bN⟩
    exact ((ns_pos_iff_stationary_l ns B).mpr st).2 BNS

end YesMetaZFC.SetTheory.Pmax
