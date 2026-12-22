import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramTable
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection

/-! # 有限基关系表的截取和搬运

代表值有共同的传递界时，外部谓词可换成该界上的迹。
对整张表只须搬运一个有界公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
theoremₛ rdg_test_cut_l (tr : M.TransitiveSet T) (ap : Ra_cut_d A T P)
    (cd : Ra_cut_d C T D) (xt : M.mem x T) :
    Rdg_test_d A C i x y z t ↔ Rdg_test_d P D i x y z t := by
  have pred : Ra_cut_d A x y ↔ Ra_cut_d P x y := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun u => iff_congr Iff.rfl (and_congr_right fun ux =>
      ⟨ap.2 u (tr _ xt u ux),fun h => (ap.1 u h).2⟩)
  have card : M.mem x C ↔ M.mem x D := ⟨cd.2 x xt,fun h => (cd.1 x h).2⟩
  simp only [Rdg_test_d,pred,card]

theoremₛ rdg_table_cut_l (tr : M.TransitiveSet T)
    (ap : Ra_cut_d A T P) (cd : Ra_cut_d C T Q) (sub : M.MemberSubset T X) (fn : Fn0_d D T f) :
    Rdg_table_d ω D B R X f A C ↔ Rdg_table_d ω D B R T f P Q := by
  have law i a b c h : Rdg_eval_d X f A C i a b c h ↔ Rdg_eval_d T f P Q i a b c h := by
    constructor
    · rintro ⟨x,_,y,_,z,_,w,_,ax,by',cz,hw,test⟩
      have xt := (fn.bound_l ax).2
      exact ⟨x,xt,y,(fn.bound_l by').2,z,(fn.bound_l cz).2,w,(fn.bound_l hw).2,ax,by',cz,hw,
        (rdg_test_cut_l tr ap cd xt).mp test⟩
    · rintro ⟨x,xt,y,yt,z,zt,w,wt,ax,by',cz,hw,test⟩
      exact ⟨x,sub _ xt,y,sub _ yt,z,sub _ zt,w,sub _ wt,ax,by',cz,hw,
        (rdg_test_cut_l tr ap cd xt).mpr test⟩
  exact ⟨fun old => ⟨fn,fun i iw a ad b bd c xc h hd =>
    (old.2 i iw a ad b bd c xc h hd).trans (law ..)⟩,
    fun new => ⟨fn.mono_target_l sub,fun i iw a ad b bd c xc h hd =>
    (new.2 i iw a ad b bd c xc h hd).trans (law ..).symm⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rdg_table_d.image_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ty : M.TransitiveSet Y) (map : Ra_delta_map_d k X Y j)
    (fin : Ra_fin_map_d k X A Y P j) (cl : Ra_closed_d C X) (card : Ra_fin_map_d k X C Y Q j)
    (dd : Rd_entry_d D D' j) (bb : Rd_entry_d B B' j) (rr : Rd_entry_d R R' j)
    (fg : Rd_entry_d f g j) (wn : M.mem ω X)
    (tab : Rdg_table_d ω D B R X f A C) : Rdg_table_d ω D' B' R' Y g P Q := by
  have fx := map.inject.1.input_mem_of_pairMember fg
  obtain_dep ⟨T,tx,tr,ft⟩ := ja_transitive_enclosure_l Z lx fx
  obtain_dep ⟨U,uy,tu⟩ := map.inject.1.2.2 T tx
  obtain_dep ⟨H,ah⟩ := ra_cut_exists_l k A T
  obtain_dep ⟨L,cl'⟩ := ra_cut_exists_l k C T
  obtain_dep ⟨H',_,hh⟩ := map.inject.1.2.2 H ((ja_value_closed_l K oa lx).2 T tx H ah)
  obtain_dep ⟨L',_,ll⟩ := map.inject.1.2.2 L (cl.2 T tx L cl')
  have fn := tab.1.retarget_l (C := T) (fun _ _ e => (rd_entry_transitive_l tr ft e).2)
  have gn : Fn0_d D' U g := by
    transferₛ from fn via map.delta using [dd,tu,fg,fn0_delta_l] reading fn0_sat_l
  have old := (rdg_table_cut_l tr ah cl' (ja_value_trans_l K lx T tx) fn).mp tab
  apply (rdg_table_cut_l (fin.transitive tu tr) (fin.cut tu hh ah) (card.cut tu ll cl') (ty U uy) gn).mpr
  have ww := map.omega_l k Z hw wn
  transferₛ from old via map.delta using [ww,dd,bb,rr,tu,fg,hh,ll,k,rdg_table_delta_l] reading rdg_table_sat_l

end YesMetaZFC.SetTheory.InnerModel
