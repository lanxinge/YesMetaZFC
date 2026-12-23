import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDecoding
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation

/-! # 完整测度表上全部名字的有界隶属判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c j d d' f g P i x y a b A n h F q p u m : M.Domain}
variable {L T K C l : M.Domain}

/-- 在行号层 X 上用完整测试表比较两个名字。
共同值域界 C 随这对系数变化，因而 X 本身不用属于 X。 -/
set_predicate Eg_link_d / eg_link_m (ω X d L P p q) in M using (Extensional M) :=
  ⟪∃ m ∈ ω, ∃ a ∈ X, ∃ f ∈ X, rd_triple0_sat_l(p,m,a,f) ∧
    ∃ n ∈ ω, ∃ b ∈ X, ∃ g ∈ X, rd_triple0_sat_l(q,n,b,g) ∧
    ∃ C ∈ X, (∀ u ∈ C, u ⊆ C) ∧ f ∈ C ∧ g ∈ C ∧
    ∃ c ∈ X, ∃ T ∈ X, eg_check_sat_l[false] (ω,X,d,L,C,m,a,f,n,b,g,c,T) ∧ rd_entry0_sat_l(c,T,P)⟫

theoremₛ eg_link_delta_l {l} (ω X d L P p q : Term l) :
    (eg_link_m ω X d L P p q).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (rd_triple0_delta_l ..) <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .conj (rd_triple0_delta_l ..) <|
    .existsMem _ <| .conj (.forallMem _ (.atom ..)) <| .conj (.mem ..) <| .conj (.mem ..) <|
    .existsMem _ <| .existsMem _ <| .conj (eg_check_delta_l ..) (rd_entry0_delta_l ..)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_denote_d.link_l (hw : M.IsOmega ω)
    (lx : InnerModel.Ja_value_d A L X) (ht : Ra_height_d L X)
    (edge : Eg_edge_d k ω X Y j d L F) (piece : Eg_piece_d ω L F X P)
    (left : Eg_denote_d ω X j d L X p x) (right : Eg_denote_d ω X j d L X q y) :
    Eg_link_d ω X d L P p q ↔ M.mem x y := by
  haveₛ⟨d',crit,ld⟩ := edge.critical
  haveₛ⟨m,a,f,tag,fst,ax⟩ := left
  haveₛ⟨n,b,g,key,snd,by'⟩ := right
  have wl := hw.subset_limitOrdinal k (crit.limit_l Z edge.map)
  have low {n a} (nw : M.mem n ω) (inj : Co_inj0_d n L a) :=
    eg_support_mem_l Z hw ht edge.src.closed nw inj (fun i h => edge.length.transitive _ edge.above _ (wl i h))
  have eq {C} (cx : M.mem C X) (tc : M.TransitiveSet C) (fc : M.mem f C) (gc : M.mem g C) :=
    (fst.bound_l tc fc).compare_l Z hw edge.length lx crit.source cx (snd.bound_l tc gc)
      edge.src edge.map crit.image (fun _ h => h) ld edge.trace (fun _ h => h) ax by' false piece
  constructor
  · rintro ⟨_,_,_,_,_,_,tag',_,_,_,_,_,_,key',C,cx,tc,fc,gc,c,_,T,tx,test,hit⟩
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    obtain ⟨rfl,rfl,rfl⟩ := key.unique_l key'
    exact (eq cx tc fc gc).mpr ⟨c,T,tx,test,hit⟩
  intro xy
  haveₛ⟨u,ux,fg⟩ := edge.src.closed.pair_l k fst.2.2.1 snd.2.2.1
  haveₛ⟨C,cx,tc,uc⟩ := ja_transitive_enclosure_l Z lx ux
  haveₛ⟨fc,gc⟩ := po_pair_bound_l tc uc fg
  haveₛ⟨c,T,tx,test,hit⟩ := (eq cx tc fc gc).mp xy
  haveₛ⟨_,lw,cc,_⟩ := id test
  exact ⟨m,fst.1,a,low fst.1 fst.2.1,f,fst.2.2.1,tag,n,snd.1,b,low snd.1 snd.2.1,g,snd.2.2.1,key,
    C,cx,tc,fc,gc,c,low lw cc,T,tx,test,hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
