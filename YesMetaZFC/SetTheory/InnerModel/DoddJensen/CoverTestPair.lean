import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestOperation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestSubroutine

/-! # 同坐标内形成和拆开二元组

一对代表可以逐行配对。反之，若商点是有序对，两个坐标都能在原支撑上
读取。分解不要求源函数在每个输入上返回有序对。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r Ξ c E d A Q : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R E} {dst : Spred_d I d t.U A Q}
  (law : Dj_pred_los_d t src dst) {s : Dj_site_m t}
local_alias "Src" => smdl_structure_l I (R := E) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := Q) dst.1.2.1
variable {G S : M.Domain}

/-- 在同一支撑上能逐点施行操作 G。 -/
def Dj_callable_d {l : M.Models KP} (t : Dj_collapse_m l R η L a X N r Ξ) (G : M.Domain) : Prop :=
  ∀ {s : Dj_site_m t} (x : Dj_val_m s), ∃ y : Dj_val_m s, ∀ i, M.mem i s.v →
    ∀ u v, x.at_d i u → y.at_d i v → Rd_entry_d u v G

theoremₛ Dj_target_m.call_l {ω Y} {h : Dj_test_m k ω R η L a X Y N r} (t : Dj_target_m h)
    (pr : Ra_program_d k X h.S G) (fn : M.IsSetFunctionFromTo I G X X) : Dj_callable_d t.toDj_collapse_m G := by
  intro s x
  obtain_dep ⟨p,px,read⟩ := pr
  obtain_dep ⟨y,out⟩ := x.calc_l Z px
  refine ⟨y,?_⟩
  intro i iv u v iu iv'
  obtain_dep ⟨w,_,uw⟩ := fn.2.2 u (x.mem_l iu)
  have b := h.base_l Z
  have eq := (read u w uw).unique_l Z b.trans b.closed h.grade.functions_l.1 (out i iv u v iu iv')
  exact eq ▸ uw

theoremₛ Dj_tracks_d.apply_l (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
    (call : Dj_callable_d t G) (x : Dj_val_m s) :
    ∃ y : Dj_val_m s, Rd_entry_d x.val y.val S ∧
      ∀ i, M.mem i s.v → ∀ u v, x.at_d i u → y.at_d i v → Rd_entry_d u v G := by
  obtain_dep ⟨y,row⟩ := call x
  have hit : x.two_d y (fun a b => Rd_entry_d a b G) := (s.win.principal_l Z s.coord).mono_l row
  exact ⟨y,tr.read_l Z hit,row⟩

include law

/-- 若目标在某个坐标上的实参有 Σ₁ 见证，可以在该坐标选出一个代表。 -/
theoremₛ Dj_pred_los_d.witness_l {n} (u : Fin n → Dj_val_m s)
    (σ : Env Dst n) (args : ∀ i, (u i).val = (σ.bound i).val)
    {φ : Formula 1 (n+1)} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed)
    (yes : ∃ y, Formula.satisfies (σ.push y) φ) :
    ∃ y : Dj_val_m s, Formula.satisfies (σ.push ⟨y.val,y.inside_l⟩) φ := by
  let f i := (u i).fn
  have fw i : M.mem (f i) s.W := (u i).member
  have out i : Dj_output_d t.F t.B (f i) s.ξ (σ.bound i).val := args i ▸ (u i).out
  obtain_dep ⟨W,g,_,gw,_,pick⟩ := law.select s f fw pr hc
  obtain_dep ⟨z,zu,gz⟩ := t.total_l Z s gw
  let y : Dj_val_m s := ⟨g,z,gw,gz⟩
  let v : Dst.Domain := ⟨z,zu⟩
  have pos := law.sigma_l Z (.existsE pr) hc s f fw σ out
  have hit := law.sigma_l Z pr hc s (Fin.cases g f) (Fin.cases gw fw) (σ.push v) (Fin.cases gz out)
  obtain_dep ⟨i,iv,ok,good⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) (s.win.inter_l Z pos hit)
  obtain_dep ⟨ρ,row⟩ := s.env_l Z src iv fw
  obtain_dep ⟨w,wx,iw⟩ := y.row_l iv
  let l : Src.Domain := ⟨w,wx⟩
  have some := (Formula.satisfies_exists_iff ..).mp
    ((ok ρ row).mpr ((Formula.satisfies_exists_iff ..).mpr yes))
  obtain ⟨read,sel⟩ := pick i iv ρ row
  exact ⟨y,(good (ρ.push l) (Fin.cases iw row)).mp (sel (read.mpr some) l iw)⟩

namespace Dj_val_m
variable (x y : Dj_val_m s)

theoremₛ pack_l : ∃ p : Dj_val_m s, KPair_d M p.val x.val y.val ∧ p.three_d x y (KPair_d M) := by
  let φ := kpair0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let σ : Env Dst 2 := ⟨Fin.cases ⟨x.val,x.inside_l⟩ (fun _ => ⟨y.val,y.inside_l⟩),fun _ => ⟨x.val,x.inside_l⟩⟩
  have read (w : Dst.Domain) : Formula.satisfies (σ.push w) (pr_base_m φ) ↔ KPair_d M w.val x.val y.val :=
    (pr_base_sat_l I k dst t.iso.transitive _ φ (kpair0_delta_l ..)).trans
      (kpair0_sat_l Z.1 _ .newest (.bound 1) (.bound 2))
  obtain_dep ⟨v,vu,tag⟩ := (law.closed_l Z).1.pair_l k x.inside_l y.inside_l
  obtain_dep ⟨p,hp⟩ := law.witness_l Z (Fin.cases x (fun _ => y)) σ (Fin.cases rfl (fun _ => rfl))
    (φ := pr_base_m φ) (.bounded (.pure (kpair0_delta_l ..)))
    (pr_base_closed_l φ (kpair0_m_freeClosed _ _ _ rfl rfl rfl)) ⟨⟨v,vu⟩,(read _).mpr tag⟩
  have pair := (read ⟨p.val,p.inside_l⟩).mp hp
  exact ⟨p,pair,(p.pair_l Z x y).mono_l fun _ row _ _ _ a b c => (row _ _ _ a b c).mpr pair⟩

omit law in
theoremₛ is_pair_l : x.on_d (fun p => (∃ a b, KPair_d M p a b) ↔ ∃ a b, KPair_d M x.val a b) :=
  x.delta₁_l Z (φ := ri_valid_m .newest) (ri_valid_delta_l ..) (ri_valid_m_freeClosed _ rfl)
    (fun ρ => ri_valid_sat_l Z.1 ρ .newest)

theoremₛ unpack_l {a b} (pair : KPair_d M x.val a b) :
    ∃ u v : Dj_val_m s, u.val = a ∧ v.val = b := by
  let φ := kpair0_m (.bound 2 : Term 3) (.bound 1) .newest
  let σ : Env Dst 1 := ⟨fun _ => ⟨x.val,x.inside_l⟩,fun _ => ⟨x.val,x.inside_l⟩⟩
  have read (l r : Dst.Domain) :
      Formula.satisfies ((σ.push l).push r) (pr_base_m φ) ↔ KPair_d M x.val l.val r.val :=
    (pr_base_sat_l I k dst t.iso.transitive _ φ (kpair0_delta_l ..)).trans
      (kpair0_sat_l Z.1 _ (.bound 2) (.bound 1) .newest)
  obtain ⟨au,bu⟩ := pair.mem_l M t.iso.transitive x.inside_l
  have pr : Pr_sigma1_d (pr_base_m φ) := .bounded (.pure (kpair0_delta_l ..))
  have cl := pr_base_closed_l φ (kpair0_m_freeClosed _ _ _ rfl rfl rfl)
  obtain_dep ⟨u,hu⟩ := law.witness_l Z (fun _ => x) σ (fun _ => rfl) (.existsE pr) cl
    ⟨⟨a,au⟩,(Formula.satisfies_exists_iff ..).mpr ⟨⟨b,bu⟩,(read _ _).mpr pair⟩⟩
  obtain_dep ⟨v,hv⟩ := law.witness_l Z (Fin.cases u (fun _ => x)) (σ.push ⟨u.val,u.inside_l⟩)
    (Fin.cases rfl (fun _ => rfl)) pr cl ((Formula.satisfies_exists_iff ..).mp hu)
  exact ⟨u,v,kpair_injective_l M ((read ⟨u.val,u.inside_l⟩ ⟨v.val,v.inside_l⟩).mp hv) pair⟩

end Dj_val_m
end YesMetaZFC.SetTheory.InnerModel
