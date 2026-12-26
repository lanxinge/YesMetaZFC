import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyRelation
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeElementary

/-! # 原关系图族上的逐站检验 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R S j g P i x a b t h D p u α β : M.Domain}
variable {B L Q T U W G O y w l : M.Domain}
variable {G' H' O' : M.Domain}

/-- 在原关系呈示上逐站检验复制图。一个源站可有多条记录。 -/
def Ilc_columns_d (l : M.Models KP) (B O O' L : M.Domain)
    (test : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  ∀ ⦃i t j a X R b Y S⦄, M.mem i B → Ilc_link_d L i t j →
    Rd_entry_d i a O → Smdl_d (kp_pair_l l) a X R → Rd_entry_d t b O' →
    Smdl_d (kp_pair_l l) b Y S → test a X b Y j

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (one : It_diagram_d I ω α T O G) (two : It_diagram_d I ω β U O' G')
    (bs : M.MemberSubset B α) (ds : M.MemberSubset D β)
    (raw : Ilc_raw_d k B O G D O' G' L) (target : It_cone_d I ω D O' G' e W Q H')
    (hw : M.IsOmega ω) (rows : ∀ i h, Rd_entry_d i h P ↔ M.mem i B ∧ Ilc_row_d L H' i h)
include Z one two bs ds raw target hw rows

/-- 把逐站结论化为沿目标投影复合后的检验。只需证明该性质沿投影双向传递。 -/
theoremₛ Ilc_raw_d.columns_l (test : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (pass : ∀ ⦃a X t b Y S j g h⦄, Rd_entry_d t b O' → Smdl_d I b Y S → Rd_entry_d t g H' →
      M.IsSetRelation I h → Fn0_d X Y j → (∀ x w, Rd_entry_d x w h ↔ ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y w g) →
      (test a X b Y j ↔ test a X e W h)) :
    (∀ ⦃i h a X R⦄, Rd_entry_d i h P → Rd_entry_d i a O → Smdl_d I a X R → test a X e W h) ↔
      Ilc_columns_d k B O O' L test := by
  have cone := target.toIt_embedding_d.realizer_l Z hw
  have through {i t j h a X R b Y S g}
      (hi : Rd_entry_d i h P) (link : Ilc_link_d L i t j)
      (ic : Rd_entry_d i a O) (mx : Smdl_d I a X R)
      (te : Rd_entry_d t b O') (my : Smdl_d I b Y S) (tg : Rd_entry_d t g H') :
      test a X b Y j ↔ test a X e W h := by
    haveₛ⟨ib,row⟩ := (rows _ _).mp hi
    have rel : M.IsSetRelation I h := by
      intro p ph
      haveₛ⟨x,w,pair,_⟩ := (row _).mp ph
      exact ⟨x,w,pair⟩
    exact pass te my tg rel (raw.maps ib link ic mx te my).1
      (fun x w => (row.read_l k).trans (raw.value_l Z one two bs ds cone ib link tg))
  constructor
  · intro all i t j a X R b Y S ib link ic mx te my
    haveₛ⟨g,tg⟩ := (target.domain _).mp (raw.index ib link)
    haveₛ⟨h,row,_⟩ := raw.row_l Z one two bs ds cone ib ic mx
    have hi := (rows _ _).mpr ⟨ib,row⟩
    exact (through hi link ic mx te my tg).mpr (all hi ic mx)
  intro all i h a X R hi ic mx
  have ib := ((rows _ _).mp hi).1
  haveₛ⟨t,j,link⟩ := raw.total _ ib
  have td := raw.index ib link
  haveₛ⟨g,tg⟩ := (target.domain _).mp td
  haveₛ⟨b,Y,S,te,my⟩ := two.model_l Z (ds _ td)
  exact (through hi link ic mx te my tg).mp (all ib link ic mx te my)

/-- 完全初等性用原公式码消去目标投影。 -/
theoremₛ Ilc_raw_d.full_l (out : It_realizer_d Z B O G W Q P) :
    It_embedding_d I ω B O G e W Q P ↔ Ilc_columns_d k B O O' L (fun a X b Y j => Smap_d I ω a b X Y j) := by
  have pass := raw.columns_l Z one two bs ds target hw rows
    (fun a X b Y j => Smap_d I ω a b X Y j) (by
      intro a X t b Y S j g h te my tg pair fn comp
      have leg := target.elementary _ _ _ _ _ tg te my
      constructor
      · intro top
        haveₛ⟨u,good,spec⟩ := smap_comp_kp_l k top leg
        have eq := good.1.1.1.1.eq_of_pairMember_iff Z.1 pair fun x w => (spec x w).trans (comp x w).symm
        exact eq ▸ good
      intro low
      exact smap_factor_l I Z low leg (fn0_function_l k fn) fun _ _ _ xy yw => (comp _ _).mpr ⟨_,xy,yw⟩)
  exact ⟨fun emb => pass.mp fun {_ _ _ _ _} => emb.elementary _ _ _ _ _,
    fun all => ⟨target.model,out.function,out.domain,fun _ _ _ _ _ hi => pass.mpr all hi,out.commute⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
