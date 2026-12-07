import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledHistory
import YesMetaZFC.SetTheory.HereditaryFunction
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # 实际单模型历史进入受保护的遗传小片段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 同一批实际枚举和极限腿给出 ω₁×ω 到末行载体的满射。 -/
theorem co_terminal_size_l {ω Ω γ T Q G H E z c₀ κ₀ J₀ S d Y R : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω Ω) (lim : M.IsLimitOrdinal Ω)
    (Ωγ : M.mem Ω γ) (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S γ T Q G H E)
    (Ωd : Rd_entry_d Ω d Q) (dst : Smdl_d I d Y R) : M.CardinalLessOrEqual I Y Ω := by
  obtain_dep ⟨diag,linear,_,stages,ef,eb,_,_,limits,_⟩ := hist
  have inside := diag.order.ordinal.transitive Ω Ωγ
  obtain_dep ⟨T₀,ord,sub,order⟩ := il_order_prefix_l Z diag.order lim.1 inside
  obtain_dep ⟨Q₀,G₀,pre,_,_,models,arrows⟩ := il_diagram_prefix_l Z diag inside ord sub order
  obtain_dep ⟨P,cone,_⟩ := il_input_limit_l Z diag linear limits Ωγ lim Ωd dst
    (fun i c ic => ((models i c).mp ic).2) (fun i j f ijf => ((arrows i j f).mp ijf).2)
  have en : Ja_enum_d I ω Ω Q₀ E := by
    refine ⟨ef,?_,?_⟩
    · intro i
      refine ⟨fun hi => ?_,fun ⟨e,ie⟩ => (eb i e ie).2⟩
      obtain_dep ⟨_,_,_,_,_,_,row⟩ := stages i (inside i hi)
      obtain_dep ⟨e,_,ie,_⟩ := row hi
      exact ⟨e,ie⟩
    · intro i e c X R ie ic pair
      obtain ⟨iΩ,ic⟩ := (models i c).mp ic
      obtain_dep ⟨d,V,W,id,_,src,row⟩ := stages i (inside i iΩ)
      have eq := diag.model_function.2 i d c id ic
      subst d
      obtain_dep ⟨ev,ew⟩ := kpair_injective_l M src.1.1 pair
      subst V W
      obtain_dep ⟨f,_,if',fn,_,onto⟩ := row iΩ
      have eq := ef.2 i f e if' ie
      exact eq ▸ ⟨fn,onto⟩
  obtain_dep ⟨A,f,prod,fn,onto,_⟩ := cone.enumeration_l Z pre (fun _ h => h) en
  exact ZF.ordinal_image_bound_l I Z lim.1 (ZF.infinite_product_l I Z hw inf
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) inf.2 prod) fn onto

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 受保护的 Hχ 包含同一完整实际历史的序、模型、映射、滤子和枚举表，以及末行载体。 -/
theorem co_history_hchi_l {ω Ω γ T Q G H E z c₀ X₀ R₀ κ₀ J₀ S d Y R χ K : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (lim : M.IsLimitOrdinal Ω) (inf : M.IsInfiniteCardinal I ω Ω)
    (hγ : M.SuccessorOf γ Ω) (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ K)
    (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S γ T Q G H E)
    (zero : ∀ x, ¬ M.mem x z) (root : Smdl_d I c₀ X₀ R₀) (κX : M.mem κ₀ X₀) (JX : M.mem J₀ X₀)
    (Ωd : Rd_entry_d Ω d Q) (trY : M.TransitiveSet Y) (dst : Smem_d I d Y R) :
    M.mem γ K ∧ M.mem T K ∧ M.mem Q K ∧ M.mem G K ∧ M.mem H K ∧ M.mem E K ∧ M.mem Y K := by
  have Ωγ := hγ.predecessor_mem
  have wχ := reg.isCardinal.1.transitive Ω Ωχ ω wΩ
  have kl := reg.isLimitOrdinal
  have size := co_terminal_size_l Z hw inf lim Ωγ hist Ωd dst.1
  have YK := (layer Y).mpr (ZF.hmem_of_subset_l I Z kl trY (fun _ h => h) Ωχ size)
  obtain_dep ⟨diag,linear,zc,stages,ef,eb,hb,steps,_,_⟩ := hist
  have γχ : M.mem γ χ := by
    obtain_dep ⟨η,ηχ,Ωη⟩ := kl.2.2 Ω Ωχ
    exact ordinal_down_l kp diag.order.ordinal kl.1 (fun x hx => ((hγ x).mp hx).elim
      ((kl.1.mem ηχ).transitive Ω Ωη x) (fun eq => (Z.1.eq_of_same_members x Ω eq).symm ▸ Ωη)) ηχ
  have γK := ZF.h_ordinal_l I Z kl layer γχ
  have ωK := ZF.h_ordinal_l I Z kl layer wχ
  have ΩK := ZF.h_ordinal_l I Z kl layer Ωχ
  have closed := ZF.h_transitive_l I Z layer
  have carrier i c X W (ic : Rd_entry_d i c Q) (src : Smem_d I c X W) : M.mem X K := by
    have iγ := (diag.model_domain i).mpr ⟨c,ic⟩
    rcases ((hγ i).mp iγ).imp id (Z.1.eq_of_same_members i Ω) with iΩ | eq
    · have data := co_stage_read_l Z diag stages iγ ic src
      exact (layer X).mpr (ZF.hmem_of_subset_l I Z kl data.1 (fun _ h => h) wχ (co_enum_read_l Z (data.2 iΩ)).1)
    · subst i
      have eq := diag.model_function.2 Ω c d ic Ωd
      subst c
      exact (smdl_unique_l I src.1 dst.1).1.symm ▸ YK
  have relation {X W f} (XK : M.mem X K) (WK : M.mem W K) (fn : M.IsSetFunctionFromTo I f X W) : M.mem f K :=
    ZFC.h_function_l CM hw reg wχ layer XK (fn.mono_target_l I (closed W WK))
  have TK := ZFC.h_relation_l CM hw reg wχ layer γK γK (R := T) (fun p pT => by
    obtain_dep ⟨i,j,pair⟩ := diag.order.relation p pT
    obtain ⟨iγ,jγ⟩ := diag.order.bound i j ⟨p,pair,pT⟩
    exact ⟨i,iγ,j,jγ,pair⟩)
  have codeK i c (ic : Rd_entry_d i c Q) : M.mem c K := by
    obtain_dep ⟨c',X,W,ic',_,src,_⟩ := stages i ((diag.model_domain i).mpr ⟨c,ic⟩)
    have eq := diag.model_function.2 i c' c ic' ic
    subst c'
    have XK := carrier i c X W ic src
    have WK := ZFC.h_relation_l CM hw reg wχ layer XK XK (R := W) (fun p hp => by
      obtain_dep ⟨x,y,pair⟩ := src.1.2.2.1 p hp
      obtain_dep ⟨hx,hy,_⟩ := (src.2 x y).mp ⟨p,pair,hp⟩
      exact ⟨x,hx,y,hy,pair⟩)
    exact ZFC.h_kpair_l CM hw reg wχ layer src.1.1 XK WK
  have QK := ZFC.h_function_l CM hw reg wχ layer γK (F := Q) ⟨diag.model_function,diag.model_domain,fun i hi => by
    obtain_dep ⟨c,ic⟩ := (diag.model_domain i).mp hi
    exact ⟨c,codeK i c ic,ic⟩⟩
  have GK := ZFC.h_function_l CM hw reg wχ layer TK (F := G) ⟨diag.map_function,diag.map_domain,fun p pT => by
    obtain_dep ⟨i,j,pair⟩ := diag.order.relation p pT
    obtain ⟨iγ,jγ⟩ := diag.order.bound i j ⟨p,pair,pT⟩
    obtain_dep ⟨f,pf⟩ := (diag.map_domain p).mp pT
    obtain_dep ⟨c,X,R,ic,_,src,_⟩ := stages i iγ
    obtain_dep ⟨d,Y,W,jd,_,dst,_⟩ := stages j jγ
    have map := diag.elementary i j f c X R d Y W ⟨p,pair,pf⟩ ic jd src.1 dst.1
    exact ⟨f,relation (carrier i c X R ic src) (carrier j d Y W jd dst) map.1.1,pf⟩⟩
  have enumDom : M.IsDomainOf I Ω E := by
    intro i
    refine ⟨fun iΩ => ?_,fun ⟨e,ie⟩ => (eb i e ie).2⟩
    obtain_dep ⟨_,_,_,_,_,_,row⟩ := stages i ((hγ i).mpr (.inl iΩ))
    obtain_dep ⟨e,_,ie,_⟩ := row iΩ
    exact ⟨e,ie⟩
  have EK := ZFC.h_function_l CM hw reg wχ layer ΩK (F := E) ⟨ef,enumDom,fun i iΩ => by
    obtain_dep ⟨c,X,W,ic,_,src,row⟩ := stages i ((hγ i).mpr (.inl iΩ))
    obtain_dep ⟨_,e,ie,fn,_⟩ := co_enum_read_l Z (row iΩ)
    exact ⟨e,relation ωK (carrier i c X W ic src) fn,ie⟩⟩
  have filterK i U (iU : Rd_entry_d i U H) : M.mem U K := by
    obtain_dep ⟨iγ,j,sj⟩ := hb i U iU
    have jγ := diag.order.ordinal.transitive i iγ j sj.predecessor_mem
    obtain_dep ⟨c,X,R,jc,_,src,_⟩ := stages j jγ
    obtain_dep ⟨d,Y,W,id,_,dst,_⟩ := stages i iγ
    obtain_dep ⟨f,jf⟩ := diag.map_l Z (linear j i iγ sj.predecessor_mem)
    obtain_dep ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z zero j jγ)
    have main := diag.elementary z j p c₀ X₀ R₀ c X R zp zc jc root src.1
    obtain_dep ⟨a,_,ka⟩ := main.1.1.2.2 κ₀ κX
    obtain_dep ⟨J,_,jJ⟩ := main.1.1.2.2 J₀ JX
    obtain_dep ⟨u,iu,cert⟩ := steps.2 i j iγ sj
    have eq := steps.1.2 i u U iu iU
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,_⟩ := cert p a J c X R d Y W f zp ka jJ jc src.1 id dst.1 jf
    exact ZF.h_subsets_l I Z kl layer (carrier j c X R jc src) U (eq ▸ pos.2.1)
  let φ : UnarySchema 1 := { code := closedₛ .existsE (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρ : Env M 1 := ⟨fun _ => H,fun _ => H⟩
  have hf i : φ.denote ρ i ↔ ∃ u, Rd_entry_d i u H := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D,dr⟩ := ZF.separation_exists_d Z φ ρ γ
  have dom : M.IsDomainOf I D H := fun i => (dr i).trans ((and_congr_right fun _ => hf i).trans
    ⟨And.right,fun ⟨u,iu⟩ => ⟨(hb i u iu).1,u,iu⟩⟩)
  have DK := ZF.h_subsets_l I Z kl layer γK D (fun i hi => ((dr i).mp hi).1)
  have HK := ZFC.h_function_l CM hw reg wχ layer DK (F := H) ⟨steps.1,dom,fun i hi => by
    obtain_dep ⟨U,iu⟩ := (dom i).mp hi
    exact ⟨U,filterK i U iu,iu⟩⟩
  exact_pack ⟨γK,TK,QK,GK,HK,EK,YK⟩

theorem co_hchi_tuple_l {ω χ K : M.Domain} (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ)
    (wχ : M.mem ω χ) (layer : H_d I χ K) {n : Nat} {v : Fin (n + 1) → M.Domain} {r : M.Domain}
    (code : Rt_tuple_d v r) (slots : ∀ i, M.mem (v i) K) : M.mem r K := by
  induction n generalizing r with
  | zero => exact code.symm ▸ slots 0
  | succ n ih =>
    obtain_dep ⟨q,pair,tail⟩ := code
    exact ZFC.h_kpair_l CM hw reg wχ layer pair (slots 0) (ih tail (fun i => slots i.succ))

/-- 每个递归记录的四张表是末记录各表的子集，故整个实际递归图同样属于 Hχ。 -/
theorem co_history_run_hchi_l {ω Ω z c κ J S γ F T Q G H E r χ K : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ K)
    (hγ : M.SuccessorOf γ Ω) (run : M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F γ)
    (last : Rd_entry_d Ω r F) (code : Rt_tuple_d (fun i : Fin 6 => [γ,T,Q,G,H,E].get i) r)
    (γK : M.mem γ K) (TK : M.mem T K) (QK : M.mem Q K) (GK : M.mem G K) (HK : M.mem H K) (EK : M.mem E K) : M.mem F K := by
  let w : Fin 6 → M.Domain := fun i => [γ,T,Q,G,H,E].get i
  have seq := co_sequence_of_next_l Z run
  have ⟨_,endHist⟩ := seq.read_l Z last code
  have endDiag : It_diagram_d I ω γ T Q G := endHist.1
  have linear : ∀ i j, M.mem j γ → M.mem i j → Rd_entry_d i j T := endHist.2.1
  refine ZFC.h_function_l CM hw reg wχ layer γK ⟨run.1.2.1,run.1.2.2,?_⟩
  intro i iγ
  obtain_dep ⟨s,is⟩ := (run.1.2.2 i).mp iγ
  refine ⟨s,?_,is⟩
  rcases ((hγ i).mp iγ).imp id (Z.1.eq_of_same_members i Ω) with iΩ | eq
  · obtain_dep ⟨v,cv,len,hist⟩ := seq.row i s is
    have inc := co_successor_prefix_l Z.1 run.1.1 iγ len
    have same := seq.keep i Ω s r v w iΩ is last cv code
    obtain_dep ⟨diag,_,_,_,ef,eb,hb,steps,_,_⟩ := hist
    have small (A B : M.Domain) := ZF.h_subsets_l I Z reg.isLimitOrdinal layer (B := B) (D := A)
    have aK := small (v 0) γ γK inc
    have tK := small (v 1) T TK (fun p hp => by
      obtain_dep ⟨j,k,pair⟩ := diag.order.relation p hp
      obtain_dep ⟨jv,kv⟩ := diag.order.bound j k ⟨p,pair,hp⟩
      have arrow := (diag.order.forward j k ⟨p,pair,hp⟩).elim
        (fun eq => eq.symm ▸ endDiag.order.refl k (inc k kv)) (linear j k (inc k kv))
      obtain_dep ⟨q,qp,qt⟩ := arrow
      exact kpair_unique_l M Z.1 qp pair ▸ qt)
    have qK := small (v 2) Q QK (il_table_subset_l Z diag.model_function.1 fun j c jc =>
      (same.1 j ((diag.model_domain j).mpr ⟨c,jc⟩) c).mpr jc)
    have gK := small (v 3) G GK (il_arrow_table_subset_l Z diag.order diag.map_function diag.map_domain
      fun j k f jf => (same.2.1 j k f (diag.order.bound j k (diag.map_bound_l Z jf)).2).mpr jf)
    have hK := small (v 4) H HK (il_table_subset_l Z steps.1.1 fun j u ju => (same.2.2.1 j (hb j u ju).1 u).mpr ju)
    have eK := small (v 5) E EK (il_table_subset_l Z ef.1 fun j e je => (same.2.2.2 j (eb j e je).1 e).mpr je)
    exact co_hchi_tuple_l CM hw reg wχ layer cv (Fin.cases aK (Fin.cases tK (Fin.cases qK
      (Fin.cases gK (Fin.cases hK (Fin.cases eK (fun i => Fin.elim0 i)))))))
  · subst i
    have eq := run.1.2.1.2 Ω s r is last
    exact eq.symm ▸ co_hchi_tuple_l CM hw reg wχ layer code (Fin.cases γK (Fin.cases TK (Fin.cases QK
      (Fin.cases GK (Fin.cases HK (Fin.cases EK (fun i => Fin.elim0 i)))))))

/-- 用一份位于受保护 Hχ 内的实际元组交付 NS 正确历史，供参数壳纳入初始对象。 -/
theorem co_condition_hchi_archive_l {ω Ω z c X R κ J P NS χ K : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (ns : Ns_ideal_d Ω NS)
    (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω)
    (iterable : Co_iterable_d Z ω Ω z c κ J)
    (reg : M.IsRegularCardinal I χ) (Ωχ : M.mem Ω χ) (layer : H_d I χ K) :
    ∃ a S γ F T Q G H E d Y W r J' C, M.mem a K ∧
      Rt_tuple_d (fun i : Fin 14 => [S,γ,F,T,Q,G,H,E,d,Y,W,r,J',C].get i) a ∧
      M.SuccessorOf γ Ω ∧ M.IsRecursiveSequence I (Co_next_d Z ω Ω z c κ J S) F γ ∧
      Co_history_d Z ω Ω z c κ J S γ T Q G H E ∧ Rd_entry_d Ω d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y W ∧
      It_map_d G z Ω r ∧ Rd_entry_d κ Ω r ∧ Rd_entry_d J J' r ∧ Oc_club_d Ω C ∧
      ∀ B, M.mem B J' ↔ M.mem B Y ∧ M.mem B NS := by
  obtain_dep ⟨S,γ,F,T,Q,G,H,E,d,Y,W,r,J',C,hγ,run,hist,⟨L,B,prod,power,sf⟩,⟨s,Ωs,code⟩,
    Ωd,tr,dst,zr,kΩ,jJ,club,trace⟩ := co_condition_align_ns_l CM hw hΩ ns zero root count iterable
  obtain_dep ⟨e,ei⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨e,ei.1⟩
  have regΩ := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,ei.1⟩ hΩ
  have inf : M.IsInfiniteCardinal I ω Ω := ⟨regΩ.isCardinal,ZF.exists_inclusionInjection Z I (hΩ.1.transitive ω wΩ)⟩
  obtain_dep ⟨γK,TK,QK,GK,HK,EK,YK⟩ := co_history_hchi_l CM hw wΩ regΩ.isLimitOrdinal inf hγ reg Ωχ layer hist
    zero root.model.1 root.kappa_mem root.ideal_mem Ωd tr dst
  have wχ := reg.isCardinal.1.transitive Ω Ωχ ω wΩ
  have FK := co_history_run_hchi_l CM hw reg wχ layer hγ run Ωs code γK TK QK GK HK EK
  have ωK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer wχ
  have ΩK := ZF.h_ordinal_l I Z reg.isLimitOrdinal layer Ωχ
  have LK := ZFC.h_product_l CM hw reg wχ layer ΩK ωK prod
  have sub := ZF.h_subsets_l I Z reg.isLimitOrdinal layer ΩK
  have SK : M.mem S K := by
    have fn := fn0_function_l kp sf
    exact ZFC.h_function_l CM hw reg wχ layer LK (fn.mono_target_l I (fun U uB => sub U ((power U).mp uB)))
  have closed := ZF.h_transitive_l I Z layer
  have dK := rd_entry_transitive_l closed QK Ωd |>.2
  have WK : M.mem W K := by
    obtain_dep ⟨u,v,_,yv,dv⟩ := dst.1.1
    exact closed v (closed d dK v ((dv v).mpr (.inr rfl))) W ((yv W).mpr (.inr rfl))
  obtain_dep ⟨p,pair,pr⟩ := zr
  have rK := rd_entry_transitive_l closed GK pr |>.2
  have ends := hist.1.elementary z Ω r c X R d Y W ⟨p,pair,pr⟩ hist.2.2.1 Ωd root.model.1 dst.1
  have JK := closed Y YK J' (ends.1.1.output_mem_of_pairMember jJ)
  have CK := sub C club.1.1
  let v : Fin 14 → M.Domain := fun i => [S,γ,F,T,Q,G,H,E,d,Y,W,r,J',C].get i
  have slots : ∀ i, M.mem (v i) K :=
    Fin.cases SK (Fin.cases γK (Fin.cases FK (Fin.cases TK (Fin.cases QK (Fin.cases GK (Fin.cases HK
      (Fin.cases EK (Fin.cases dK (Fin.cases YK (Fin.cases WK (Fin.cases rK (Fin.cases JK
      (Fin.cases CK (fun i => Fin.elim0 i))))))))))))))
  obtain_dep ⟨a,ca⟩ := rt_tuple_exists_l kp v
  exact_pack ⟨a,S,γ,F,T,Q,G,H,E,d,Y,W,r,J',C,co_hchi_tuple_l CM hw reg wχ layer ca slots,ca,
    hγ,run,hist,Ωd,tr,dst,⟨p,pair,pr⟩,kΩ,jJ,club,trace⟩

end YesMetaZFC.SetTheory.Pmax
