import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedRow
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RowDefect
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RowExcess

/-! # 相干行的低层分歧迫使出现越界测试
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ P x y a δ A V n h H F B L : M.Domain}
variable {Q T U W N π θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若整行在本身的索引层上作超幂且低谓词相干，低层作用产生的反例
只能说明行长尚在 d 的内部后继以下。 -/
theoremₛ Eg_defect_d.short_l (hw : M.IsOmega ω) (bad : Eg_defect_d k ω N B d L F)
    (edge : Eg_edge_d k ω X Y j d L F) (xn : M.MemberSubset X N)
    (lx : InnerModel.Ja_value_d B L X)
    (fin : Ra_fin_map_d k X A Y A j) (same : ∀ y, M.mem y X → (M.mem y B ↔ M.mem y A)) :
    Ra_number_d d N L := by
  haveₛ⟨θ,V,C,Q,W,π,R,H,x,_,card,num,lv,_,own,lc,cv,qv,cut,row,qr,lh,xh,flip⟩ := bad
  have ol := edge.length
  by_cases lt : M.mem L θ
  · exact num _ lt
  have tl : M.MemberSubset θ L := by
    rcases KP.ordinal_trichotomy_l k card.2.1 ol with e | h | h
    · exact e ▸ fun _ h => h
    · exact ol.transitive _ h
    exact (lt h).elim
  have vx := ja_value_mono_l K tl lv lx
  have low : Ra_agree_d d V X :=
    ⟨own.index,vx,own.small,fun T tx => own.power _ (xn _ tx)⟩
  have self : Ra_agree_d d V V := ⟨own.index,fun _ h => h,own.small,fun _ h _ => h⟩
  have actual := (row.agreement_l Z hw card.2.1 lv edge self low Q qv R).mp qr
  haveₛ⟨δ,crit,sub⟩ := edge.critical
  haveₛ⟨T,_,ct⟩ := edge.map.inject.1.2.2 C (vx _ cv)
  have la := ja_value_congr_l K ol lx same
  have labels y (yc : M.mem y C) := same y (edge.src.transitive _ (vx _ cv) _ yc)
  have layer := ja_value_congr_l K crit.ordinal lc labels
  have trace : Ra_cut_d A C Q := by
    rw [ra_cut_iff_l]
    exact fun y => (ra_cut_iff_l.mp cut y).trans (and_congr_right (labels y))
  have new := fin.cut ct actual trace
  haveₛ⟨_,_,_,hist,_⟩ := edge.map.history_l Z fin edge.src.transitive
    (ja_value_closed_l K ol la) crit.ordinal layer crit.image ct
  have xt := ja_value_mono_l K sub la (ra_history_sound_l Z hist).1
  have eq y (yx : M.mem y X) : M.mem y R ↔ M.mem y A :=
    ((ra_cut_iff_l.mp new) y).trans (and_iff_right (xt _ yx))
  have l := ja_value_congr_l K ol la (B := R) fun y h => (eq _ h).symm
  obtain rfl := ja_value_unique_l K l lh
  exact (flip ((eq x xh).trans (same x xh).symm)).elim

/-- 供体内部认可一条来自索引超幂的行，就不能把行号压到临界点。
否则对角集是供体内一个非空的一元测试，在主测度中为正却不在索引源中。 -/
theoremₛ Eg_row_d.large_l (hw : M.IsOmega ω) (og : M.IsOrdinal γ)
    (ln : InnerModel.Ja_value_d B γ N) (code : Smem_d I c N S)
    (loc : It_local_d I ω N S d L F) (row : Eg_row_d k ω B d L F) : ¬ Ra_number_d d N L := by
  intro num
  haveₛ⟨X,Y,j,_,_,lx,ht,edge,_,_,_,_,fam,_⟩ := row.edge_l Z hw
  haveₛ⟨_,crit,_⟩ := edge.critical
  haveₛ⟨_,a,U,P,_,_,au,pu,_,_,miss⟩ :=
    loc.excess_l Z hw (crit.limit_l Z edge.map) og ln code lx ht edge.above num
  haveₛ⟨_,_,_,_,_,measure⟩ := (fam.2.2 a U).mp au
  haveₛ⟨_,_,img,_⟩ := (measure P).mp pu
  exact miss (edge.map.inject.1.input_mem_of_pairMember img)

end YesMetaZFC.SetTheory.LargeCardinal
