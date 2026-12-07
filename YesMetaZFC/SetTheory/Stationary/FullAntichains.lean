import YesMetaZFC.SetTheory.Stationary.FullCapture
import YesMetaZFC.SetTheory.Stationary.CaptureCompatibility
import YesMetaZFC.SetTheory.Stationary.FullFine
import YesMetaZFC.Model.Forcing.CCC.Basic

/-! # Woodin 高度下全塔反链的同时有界化

在共同加强上取含指定下标的平稳细锥。捕获截迹给回归取值，正规性固定一项；
反链性随即把任意相容成员识别为该低秩项。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal YesMetaZFC.Model.Forcing.Internal
universe u

section Syntax
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Fsp_local_d / fsp_local_m (δ μ P R A c) in M using I :=
  ⟪∃ κ K, κ ∈ δ ∧ μ ∈ κ ∧ v_sat_l(κ,K) ∧
    (∀ n ∈ μ, ∀ D b, Formula.satisfies_orderedPairMem_iff(n,D,A) →
      b ∈ D → cmp_sat_l(P,R,P,c,b) → b ∈ K)⟫

end Syntax

variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 任意小于 δ 的反链族在同一泛型条件下同时有界，边界由实际秩层给出。 -/
theorem ft_generic_antichains_l {ω δ V P R A J a μ : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (ga : G a) (μδ : M.mem μ δ)
    (fn : M.IsSetFunctionFromTo I A δ J) (tasks : ∀ n D, Rd_entry_d n D A → Ft_predense_d I ω V D)
    (anti : ∀ n D, M.mem n μ → Rd_entry_d n D A → Antichain_d M P R P D) :
    ∃ κ K c, M.mem κ δ ∧ M.mem μ κ ∧ V_d I κ K ∧ G c ∧
      ∀ n D b, M.mem n μ → Rd_entry_d n D A → M.mem b D → Cmp_d M P R P c b → M.mem b K := by
  let ρ : Env M 5 := ⟨fun i => [A,R,P,μ,δ].get i,fun _ => a⟩
  let φ : UnarySchema 5 := {code := closedₛ (fsp_local_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat c : φ.denote ρ c ↔ Fsp_local_d I δ μ P R A c := readₛ fsp_local_sat_l I Z.1 ..
  have nz x (h : M.mem x P) : x ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ h)
  have localize u (hu : M.mem u P) : ∃ c, M.mem c P ∧ Entry_d M c u R ∧ Fsp_local_d I δ μ P R A c := by
    obtain_dep ⟨κ,K,c,E,U,κδ,rK,μK,hc,cu,uc,cover,ef,points⟩ := ft_woodin_capture_l zC hw wd rank
      ((carrier u).mp hu) (ZF.v_ordinal_mem_l I Z rank μδ) fn tasks
    have μκ := ZF.v_ordinal_height_l Z rK ((v_ordinal_l I rank).mem μδ) μK
    have hcP := (carrier c).mpr hc
    refine_pack ⟨c,hcP,(order c u).mpr ⟨hcP,hu,cu⟩,κ,K,κδ,μκ,rK,fun n nμ D b nd bd cp => ?_⟩
    have nκ := (v_ordinal_l I rK).transitive μ μκ n nμ
    have nU := cover n (ZF.v_ordinal_mem_l I Z rK nκ)
    obtain_dep ⟨e,_,ne⟩ := ef.2.2 n nκ
    obtain_dep ⟨cut,capture⟩ := points n D e nd ne
    obtain_dep ⟨r,hr,rb⟩ := cp
    have rc := ((order r c).mp hr.2.2).2.2
    have rcond := (carrier r).mp hr.1
    have ⟨_,X,T,ur,sr⟩ := rcond
    obtain_dep ⟨q,sq,fine⟩ := fs_fine_l I Z hw sr ((ft_le_read_l Z.1 ur uc rc).1 n nU)
    obtain_dep ⟨hq,qr⟩ := ft_stationary_refine_l I Z hw rank rcond ur (fun z hz => ((fine z).mp hz).1) sq
    have legal s (se : M.mem s e) := (carrier s).mp ((anti n D nμ nd).1 s ((cut s).mp se).2).1
    obtain_dep ⟨s,B,se,hB,_,bq,bs⟩ := ft_capture_lower_l zC hw rank rK (fun x hx => ((cut x).mp hx).1)
      uc cover hq (ft_le_trans_l Z.1 qr rc)
      (fun z hz w hw' cap => capture w hw' ((cap n).mpr ⟨((fine z).mp hz).2,nU⟩)) legal
    have bP := (anti n D nμ nd).1 b bd
    have sd := ((cut s).mp se).2
    have sP := (anti n D nμ nd).1 s sd
    have hBP := (carrier B).mpr hB
    have Bb := ft_le_trans_l Z.1 (ft_le_trans_l Z.1 bq qr) ((order r b).mp rb).2.2
    have eq := (anti n D nμ nd).2 b s bd sd
      ⟨B,⟨hBP,nz B hBP,(order B b).mpr ⟨hBP,bP.1,Bb⟩⟩,(order B s).mpr ⟨hBP,sP.1,bs⟩⟩
    exact eq.symm ▸ ((cut s).mp se).1
  obtain_dep ⟨Q,sep⟩ := ZF.separation_exists_d Z φ ρ P
  obtain_dep ⟨c,gc,cQ⟩ := g.meets a ga Q (by
    intro u hu
    obtain_dep ⟨c,cp,cu,loc⟩ := localize u hu.1
    exact ⟨c,⟨cp,nz c cp,cu⟩,(sep c).mpr ⟨cp,(sat c).mpr loc⟩⟩)
  obtain_dep ⟨κ,K,κδ,μκ,rK,loc⟩ := (sat c).mp ((sep c).mp cQ).2
  exact_pack ⟨κ,K,c,κδ,μκ,rK,gc,fun n D b h => loc n h D b⟩

end YesMetaZFC.SetTheory.Stationary
