import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Projection

/-! # 单点投影的次序与超幂高度的下界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r n z t h F q p : M.Domain}
variable {u v α m J s U G K ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X) (dx : M.mem d X)
    (base : Eo_seed_d I ω d X U) (fam : Eo_family_d k ω d ℓ X U F)
    (raw : Ew_raw_d ω d ℓ X X F G R) (col : Wc_map_d G R Y J)
include CM hw ol oa lx dx base fam raw col

/-- 两个单点支撑同时并入比较所用的支撑。共同赋值严格保序，
因此投影名在坍塌后仍按原序排列。 -/
theoremₛ Eo_family_d.increasing_l (il : M.mem i ℓ) (rl : M.mem r ℓ) (ir : M.mem i r)
    (left : Eo_coord_value_d d ℓ J i x) (right : Eo_coord_value_d d ℓ J r y) : M.mem x y := by
  haveₛ⟨p,px,ep⟩ := left
  haveₛ⟨q,qy,eq⟩ := right
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,step,nw⟩ := hw.1.2 z zw
  haveₛ⟨a,fa,zi⟩ := eg_single_support_l Z (show Num_d 0 z from zero) step il
  haveₛ⟨b,fb,zr⟩ := eg_single_support_l Z (show Num_d 0 z from zero) step rl
  haveₛ⟨m,c,mw,fc,ac,bc⟩ := eg_joint_l Z hw nw nw fa.1 fb.1
  haveₛ⟨u,ui⟩ := ac z i zi
  haveₛ⟨v,vr⟩ := bc z r zr
  haveₛ⟨e,s,t,on,ps,qt,_,read⟩ :=
    fam.compare_l CM hw ol oa lx dx base raw col px qy base.base.top mw fc.1
  exact read.mpr ((on.2 _ _ _ ui (ep _ on.1 _ ps)).2 _ _ _ vr (eq _ on.1 _ qt) ir)

/-- 只需 ℓ ≤ j(d)。对投影像作最小反例论证，无须计算每个投影的前驱数。 -/
theoremₛ Eo_family_d.height_l (diag : Ew_diag_d d ℓ J j) (ob : M.IsOrdinal b)
    (db : Rd_entry_d d b j) : M.MemberSubset ℓ b := by
  have point i := raw.project_l Z hw oa lx dx fam.source col diag db (i := i)
  obtainₛ S,read := ⟪i ∈ ℓ | ∃ x ∈ b, Eo_coord_value_d(d,ℓ,J,i,x) ∧ ¬ i ⊆ x⟫
  have all i (il : M.mem i ℓ) x (xb : M.mem x b) (p : Eo_coord_value_d d ℓ J i x) :
      M.MemberSubset i x := by
    apply Classical.byContradiction
    intro miss
    haveₛ⟨r,rs,min⟩ := KP.mem_minimal_exists_d k ⟨i,(read _).mpr ⟨il,x,xb,p,miss⟩⟩
    haveₛ⟨rl,y,yb,q,bad⟩ := (read _).mp rs
    apply bad
    intro u ur
    have ul := ol.transitive _ rl _ ur
    haveₛ⟨v,vb,h⟩ := point _ ul
    have vy := fam.increasing_l CM hw ol oa lx dx base raw col ul rl ur h q
    have sub : M.MemberSubset u v := Classical.byContradiction fun no =>
      min u ((read u).mpr ⟨ul,v,vb,h,no⟩) ur
    exact KP.ordinal_mem_transitive_of_subset_l k (ol.mem ul) (ob.mem vb) sub
      (ob.mem yb).transitive vy
  intro i il
  haveₛ⟨x,xb,h⟩ := point _ il
  exact KP.ordinal_mem_transitive_of_subset_l k (ol.mem il) (ob.mem xb)
    (all i il x xb h) ob.transitive xb

end YesMetaZFC.SetTheory.LargeCardinal
