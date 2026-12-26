import YesMetaZFC.SetTheory.Descriptive.Borel.SuslinEvaluation
open scoped YesMetaZFC.Tactic.Slim

/-! # 开条件所启用的非良基截面有无穷 Borel 码

在截面良基时，其秩的值域是序数且为节点集的满射像。
因此秩严格小于 Hartogs 界，不需要该界正则。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ In_net_d.ill_l {S Y R E ρ χ T L N F x V p P κ}
    (net : In_net_d Z S Y R E ρ χ T L N F) (val : Bsem_d I T L N F x V)
    (ok : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I Y κ) (bound : M.IsHartogsNumber I χ κ)
    (root : In_at_d 4 p χ χ) (live : ∀ y, M.mem y P ↔ M.mem y Y ∧ In_live_d S E x y) :
    M.mem p V ↔ ¬ Wf_rel_d P R := by
  rw [net.output_l Z val root]
  constructor
  · rintro ⟨y,hy,h⟩ wf
    obtain ⟨α,g,oa,fn,onto,rank⟩ := wr_exists_l I Z wf
    have py : M.CardinalLessOrEqual I P Y := ZF.exists_inclusionInjection Z I (fun t ht => ((live t).mp ht).1)
    have small := ZF.ordinal_image_bound_l I Z ok (py.comp_l Z size) fn onto
    have low := (bound.2 α oa).mpr small
    have yp := (live y).mpr ⟨hy,((net.height_l Z val net.limit hy).mp h).1⟩
    obtain ⟨a,ha,ya⟩ := fn.2.2 y yp
    letₛ D := ⟪u ∈ P | ∃ b, Rd_entry_d(u,b,g) ∧ ∃ i ∈ ρ, b ∈ i ∧ In_bit_d[2] (V,i,u)⟫
    obtain ⟨u,hu,min⟩ := wf D (fun v hv => ((hD v).mp hv).1)
      ⟨y,(hD y).mpr ⟨yp,a,ya,χ,net.limit,bound.1.transitive _ low _ ha,h⟩⟩
    obtain ⟨up,b,ub,i,hi,bi,bit⟩ := (hD u).mp hu
    obtain ⟨v,vy,vu,bv⟩ := ((net.height_l Z val hi ((live u).mp up).1).mp bit).2 b bi
    have br := net.ordinal.transitive _ hi _ bi
    have vp := (live v).mpr ⟨vy,((net.height_l Z val br vy).mp bv).1⟩
    obtain ⟨c,_,vc⟩ := fn.2.2 v vp
    have cb := ((rank.2.2 u b ub).2 c).mpr ⟨v,c,vp,vu,vc,Or.inl rfl⟩
    exact min v ((hD v).mpr ⟨vp,c,vc,b,br,cb,bv⟩) vu
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    rintro A sub ⟨y,hy⟩
    apply Classical.byContradiction
    intro fail
    letₛ D := ⟪i ∈ ρ | ∃ u ∈ A, ¬ In_bit_d[2] (V,i,u)⟫
    have ne := (hD χ).mpr ⟨net.limit,y,hy,fun h => no ⟨y,((live y).mp (sub _ hy)).1,h⟩⟩
    obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d k ⟨χ,ne⟩
    obtain ⟨ir,u,hu,lost⟩ := (hD i).mp hi
    obtain ⟨uy,good⟩ := (live u).mp (sub _ hu)
    apply lost
    apply (net.height_l Z val ir uy).mpr
    refine ⟨good,fun j ji => ?_⟩
    apply Classical.byContradiction
    intro none
    refine fail ⟨u,hu,fun v hv vu => ?_⟩
    exact none ⟨v,((live v).mp (sub _ hv)).1,vu,Classical.byContradiction fun h =>
      min j ((hD j).mpr ⟨net.ordinal.transitive _ ir _ ji,v,hv,h⟩) ji⟩

theoremₛ ib_ill_l {ω κ B S X Y R E} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω ω S) (card : M.IsInfiniteCardinal I ω κ)
    (sy : M.CardinalLessOrEqual I Y κ) (sub : M.MemberSubset X B)
    (rule : ∀ x, M.mem x B → ∃ P, (∀ y, M.mem y P ↔ M.mem y Y ∧ In_live_d S E x y) ∧
      (M.mem x X ↔ ¬ Wf_rel_d P R)) : Ib_d I ω S B X := by
  obtain ⟨χ,bound⟩ := ZF.exists_hartogsNumber Z I κ
  obtain ⟨ρ,top⟩ := ZF.exists_hartogsNumber Z I χ
  have kg := (bound.2 κ card.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have gr := (top.2 χ bound.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have kr : M.CardinalLessOrEqual I κ ρ := ZF.exists_inclusionInjection Z I
    (top.1.transitive κ (top.1.transitive _ gr _ kg))
  have inf : M.IsInfiniteCardinal I ω ρ := ⟨top.isCardinal Z I,card.2.comp_l Z kr⟩
  have inc := hw.subset_limitOrdinal k (ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf)
  obtain ⟨A,addr⟩ := ZF.fseq_space_exists_l I Z hw ρ
  have ss := ZF.fseq_bound_l I Z hw inf inf.2 space
  obtain ⟨T,L,N,F,⟨f,number⟩,net⟩ := in_net_l Z hw inf ss (sy.comp_l Z kr) gr R E
  have cap : Ib_closure_d I ω ρ A S B ρ := ⟨⟨hw,inc,addr,space⟩,top.1,top.1,Or.inl fun _ h => h⟩
  have data := net.data_l Z
  obtain ⟨G,table⟩ := ib_table_l Z cap data number
  obtain ⟨p,root⟩ := in_at_l Z 4 χ χ
  obtain ⟨c,pc⟩ := (table.domain p).mp (net.nodes root gr (Or.inr (Or.inr rfl)))
  refine ⟨ρ,A,c,top.1,addr,table.valid p c pc,fun x => ?_⟩
  refine (show M.mem x X ↔ M.mem x B ∧ M.mem x X from
    ⟨fun h => ⟨sub x h,h⟩,And.right⟩).trans (and_congr_right fun hx => ?_)
  obtain ⟨P,live,eq⟩ := rule x hx
  obtain ⟨V,val,_⟩ := bsem_exists_unique_l I Z data.wf N F x
  exact eq.trans ((net.ill_l Z val card.1.1 sy bound root live).symm.trans
    (table.value_l Z cap data number hx val p c pc).symm)

end YesMetaZFC.SetTheory.Descriptive
