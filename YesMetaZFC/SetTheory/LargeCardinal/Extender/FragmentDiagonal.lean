import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDecoding

/-! # 片段解码的对角集

候选码 (U,p,R) 中 p=(n,a,g)。不检查候选 R 是否真的来自扩张子。
这样在一个有界层内就能遍历全部候选，失败的码对对角化没有影响。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W : M.Domain}

set_predicate Eg_replay_d / eg_replay_m (ω d χ C H m f w y) in M using (Extensional M) :=
  ⟪∃ U ∈ H, ∃ p ∈ H, ∃ R ∈ H, rd_triple0_sat_l(w,U,p,R) ∧
    ∃ n ∈ ω, ∃ a ∈ H, ∃ g ∈ U, rd_triple0_sat_l(p,n,a,g) ∧ Eg_decode_d(ω,U,d,χ,C,H,m,f,n,a,g,R,y)⟫

private theoremₛ eg_replay_delta_l {l₀} (ω d χ C H m f w y : Term l₀) :
    (eg_replay_m ω d χ C H m f w y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (eg_decode_delta_l ..))))))))

private set_predicate Eg_diagonal_d / eg_diagonal_m (ω d χ C H m f e y) in M using (Extensional M) :=
  ⟪¬ ∃ w ∈ H, rd_entry0_sat_l(y,w,e) ∧ Eg_replay_d(ω,d,χ,C,H,m,f,w,y)⟫

include Z in
/-- 每个实际低名字与该区间内的片段都给出一份可供对角化的码。 -/
theoremₛ eg_replay_l (th : M.TransitiveSet H) (close : Rd_closed_d H)
    (wh : M.mem ω H) (uh : M.mem U H) (rh : M.mem R H) (nw : M.mem n ω)
    (ah : M.mem a H) (gu : M.mem g U) (d χ C m f : M.Domain) :
    ∃ w, M.mem w H ∧ ∀ y,
      Eg_replay_d ω d χ C H m f w y ↔ Eg_decode_d ω U d χ C H m f n a g R y := by
  obtain_dep ⟨p,tag⟩ := pc_triple_exists_l k n a g
  have ph := close .triple n a g (th _ wh _ nw) ah (th _ uh _ gu) p (rd_triple_value_l Z.1 tag)
  obtain_dep ⟨w,mark⟩ := pc_triple_exists_l k U p R
  have wk := close .triple U p R uh ph rh w (rd_triple_value_l Z.1 mark)
  refine ⟨w,wk,fun y => ⟨?_,fun h => ⟨U,uh,p,ph,R,rh,mark,n,nw,a,ah,g,gu,tag,h⟩⟩⟩
  rintro ⟨T,_,t,_,S,_,mark',l,_,q,_,h,_,tag',ok⟩
  obtain ⟨rfl,rfl,rfl⟩ := mark.unique_l mark'
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
  exact ok

include Z in
theoremₛ eg_diagonal_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (small : Ra_enumerable_d χ X) (wx : M.mem ω X) (dx : M.mem d X) (cx : M.mem χ X)
    (Cx : M.mem C X) (hx : M.mem H X) (mx : M.mem m X) (fx : M.mem f X) :
    ∃ x, M.mem x X ∧ M.MemberSubset x χ ∧
      ∀ w, M.mem w H → (∀ y, M.mem y χ → (Eg_replay_d ω d χ C H m f w y ↔ M.mem y x)) → False := by
  obtain_dep ⟨U,e,_,tr,hu,ex,fn,onto⟩ := small H hx
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ eg_diagonal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ .neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (eg_replay_delta_l ..))) }
  let ρ : Env M 8 := ⟨fun i => [ω,d,χ,C,H,m,f,e].get i,fun _ => X⟩
  have sat y : φ.toUnarySchema.denote ρ y ↔ Eg_diagonal_d ω d χ C H m f e y :=
    readₛ eg_diagonal_sat_l Z.1 ..
  obtain_dep ⟨x,xx,sep⟩ := ja_separation_l Z oa lx cx φ ρ
    (Fin.cases wx (Fin.cases dx (Fin.cases cx (Fin.cases Cx (Fin.cases hx (Fin.cases mx
      (Fin.cases fx (Fin.cases ex (fun i => i.elim0)))))))))
  refine ⟨x,xx,fun y h => ((sep y).mp h).1,?_⟩
  intro w wh read
  obtain_dep ⟨y,yw⟩ := onto w (tr H hu w wh)
  have yc := (fn.bound_l yw).1
  have row := (sep y).trans ((and_iff_right yc).trans (sat y))
  have miss : ¬ M.mem y x := fun h => (row.mp h) ⟨w,wh,yw,(read y yc).mpr h⟩
  apply miss
  apply row.mpr
  rintro ⟨v,_,yv,test⟩
  obtain rfl := (fn0_function_l k fn).1.2 y w v yw yv
  exact miss ((read y yc).mp test)

end YesMetaZFC.SetTheory.LargeCardinal
