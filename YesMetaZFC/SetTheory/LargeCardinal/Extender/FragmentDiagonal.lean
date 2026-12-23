import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDecoding

/-! # 片段解码的对角集

候选码 (U,⟨C,p⟩,R) 中 p=(n,a,g)，C 是这张图的值域界。
允许该界逐码变化，不检查候选 R 是否真的来自扩张子。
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

set_predicate Eg_replay_d / eg_replay_m (ω d χ H m f w y) in M using (Extensional M) :=
  ⟪∃ U ∈ H, ∃ t ∈ H, ∃ R ∈ H, rd_triple0_sat_l(w,U,t,R) ∧
    ∃ C ∈ U, ∃ p ∈ H, kpair0_sat_l(t,C,p) ∧
    ∃ n ∈ ω, ∃ a ∈ H, ∃ g ∈ U, rd_triple0_sat_l(p,n,a,g) ∧ eg_decode_sat_l[false] (ω,U,d,χ,C,H,m,f,n,a,g,R,y)⟫

private theoremₛ eg_replay_delta_l {l₀} (ω d χ H m f w y : Term l₀) :
    (eg_replay_m ω d χ H m f w y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.existsMem _ (.conj (rd_triple0_delta_l ..) (eg_decode_delta_l ..)))))))))))

private set_predicate Eg_diagonal_d / eg_diagonal_m (ω d χ H m f e y) in M using (Extensional M) :=
  ⟪¬ ∃ w ∈ H, rd_entry0_sat_l(y,w,e) ∧ Eg_replay_d(ω,d,χ,H,m,f,w,y)⟫

include Z in
/-- 每个实际低名字与该区间内的片段都给出一份可供对角化的码。 -/
theoremₛ eg_replay_l (th : M.TransitiveSet H) (close : Rd_closed_d H)
    (wh : M.mem ω H) (uh : M.mem U H) (rh : M.mem R H) (nw : M.mem n ω)
    (ah : M.mem a H) (gu : M.mem g U) (cu : M.mem C U) (d χ m f : M.Domain) :
    ∃ w, M.mem w H ∧ ∀ y,
      Eg_replay_d ω d χ H m f w y ↔ Eg_decode_d false ω U d χ C H m f n a g R y := by
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a g
  have ph := close .triple n a g (th _ wh _ nw) ah (th _ uh _ gu) p (rd_triple_value_l Z.1 tag)
  haveₛ⟨t,thi,pair⟩ := close.pair_l k (th _ uh _ cu) ph
  haveₛ⟨w,mark⟩ := pc_triple_exists_l k U t R
  have wk := close .triple U t R uh thi rh w (rd_triple_value_l Z.1 mark)
  refine ⟨w,wk,fun y => ⟨?_,fun h =>
    ⟨U,uh,t,thi,R,rh,mark,C,cu,p,ph,pair,n,nw,a,ah,g,gu,tag,h⟩⟩⟩
  rintro ⟨_,_,_,_,_,_,mark',_,_,_,_,pair',_,_,_,_,_,_,tag',ok⟩
  obtain ⟨rfl,rfl,rfl⟩ := mark.unique_l mark'
  obtain ⟨rfl,rfl⟩ := I.injective pair pair'
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
  exact ok

include Z in
theoremₛ eg_diagonal_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (small : Ra_enumerable_d χ X) (wx : M.mem ω X) (dx : M.mem d X) (cx : M.mem χ X)
    (hx : M.mem H X) (mx : M.mem m X) (fx : M.mem f X) :
    ∃ x, M.mem x X ∧ M.MemberSubset x χ ∧
      ∀ w, M.mem w H → (∀ y, M.mem y χ → (Eg_replay_d ω d χ H m f w y ↔ M.mem y x)) → False := by
  haveₛ⟨U,e,_,tr,hu,ex,fn,onto⟩ := small H hx
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ set! (y ω d χ H m f e) ⟪⌜eg_diagonal_m⌝ₚ(ω, d, χ, H, m, f, e, y)⟫
    delta0 := deltaₛ .neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (eg_replay_delta_l ..))) }
  let ρ := envₛ[ω,d,χ,H,m,f,e]
  have sat y : φ.toUnarySchema.denote ρ y ↔ Eg_diagonal_d ω d χ H m f e y :=
    readₛ eg_diagonal_sat_l Z.1 ..
  haveₛ⟨x,xx,sep⟩ := ja_separation_l Z oa lx cx φ ρ (by rowₛ)
  refine ⟨x,xx,fun y h => ((sep y).mp h).1,?_⟩
  intro w wh read
  haveₛ⟨y,yw⟩ := onto w (tr H hu w wh)
  have yc := (fn.bound_l yw).1
  have row := (sep y).trans ((and_iff_right yc).trans (sat y))
  have miss : ¬ M.mem y x := fun h => (row.mp h) ⟨w,wh,yw,(read y yc).mpr h⟩
  apply miss
  apply row.mpr
  rintro ⟨v,_,yv,test⟩
  obtain rfl := (fn0_function_l k fn).1.2 y w v yw yv
  exact miss ((read y yc).mp test)

end YesMetaZFC.SetTheory.LargeCardinal
