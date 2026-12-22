import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramTransfer

/-! # 在共同低层形成有限基关系表

标签集合 D 在低层 V 中，实际求值函数 f 只在高层 X 中。
在一个传递界内按有限基检验分离出的表是 ω × (D² × D²) 的子集，
由旧幂集条件收回 V。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (l : M.Models KP) in
private set_predicate Rdg_cell_d / rdg_cell_m (ω D B T f P C p) in M using l,l.1 :=
  ⟪∃ i ∈ ω, ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ∃ h ∈ D,
    Rdg_key_d(B,p,i,a,b,c,h) ∧ Rdg_eval_d(T,f,P,C,i,a,b,c,h)⟫

private theoremₛ rdg_cell_delta_l {l} (ω D B T f P C p : Term l) :
    (rdg_cell_m ω D B T f P C p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rdg_key_delta_l ..) (rdg_eval_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ rdg_low_table_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cv : Rd_closed_d V) (agree : Ra_agree_d d V X) (cl : Ra_closed_d C X)
    (wv : M.mem ω V) (dv : M.mem D V) (fx : M.mem f X) (fn : Fn0_d D X f) :
    ∃ B R, M.mem B V ∧ M.mem R V ∧ Rdg_table_d ω D B R X f A C := by
  obtain_dep ⟨B,bv,pair⟩ := ja_prod_l k cv dv dv
  obtain_dep ⟨E,ev,two⟩ := ja_prod_l k cv bv bv
  obtain_dep ⟨H,hv,row⟩ := ja_prod_l k cv wv ev
  obtain_dep ⟨T,tx,tr,ft⟩ := ja_transitive_enclosure_l Z lx fx
  obtain_dep ⟨P,ap⟩ := ra_cut_exists_l k A T
  obtain_dep ⟨Q,cq⟩ := ra_cut_exists_l k C T
  have cx := ja_value_closed_l K oa lx
  have px := cx.2 T tx P ap
  have qx := cl.2 T tx Q cq
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ rdg_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ rdg_cell_delta_l .. }
  let η : Env M 7 := ⟨fun i => [ω,D,B,T,f,P,Q].get i,fun _ => X⟩
  have sat p : φ.denote η p ↔ Rdg_cell_d ω D B T f P Q p := readₛ rdg_cell_sat_l k ..
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z oa lx (agree.sub _ hv) φ η (Fin.cases (agree.sub _ wv)
    (Fin.cases (agree.sub _ dv) (Fin.cases (agree.sub _ bv) (Fin.cases tx (Fin.cases fx
      (Fin.cases px (Fin.cases qx (fun i => i.elim0))))))))
  have rv := agree.subset_l k cv cx.1 hv rx (fun p h => ((read p).mp h).1)
  have bound := fn.retarget_l (C := T) (fun _ _ e => (rd_entry_transitive_l tr ft e).2)
  refine ⟨B,R,bv,rv,(rdg_table_cut_l tr ap cq (ja_value_trans_l K lx T tx) bound).mpr ⟨bound,?_⟩⟩
  intro i iw a ad b bd c cd h hd
  constructor
  · rintro ⟨p,pr,tag⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,key,val⟩ := (sat p).mp ((read p).mp pr).2
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tag.unique_l key
    exact val
  · intro val
    obtain_dep ⟨u,ab⟩ := I.total a b
    obtain_dep ⟨v,ch⟩ := I.total c h
    obtain_dep ⟨w,uv⟩ := I.total u v
    obtain_dep ⟨p,ip⟩ := I.total i w
    have ub := (pair u).mpr ⟨a,ad,b,bd,ab⟩
    have vb := (pair v).mpr ⟨c,cd,h,hd,ch⟩
    have ph := (row p).mpr ⟨i,iw,w,(two w).mpr ⟨u,ub,v,vb,uv⟩,ip⟩
    have key : Rdg_key_d B p i a b c h := ⟨u,ub,v,vb,ab,ch,w,uv,ip⟩
    exact ⟨p,(read p).mpr ⟨ph,(sat p).mpr ⟨i,iw,a,ad,b,bd,c,cd,h,hd,key,val⟩⟩,key⟩

end YesMetaZFC.SetTheory.InnerModel
