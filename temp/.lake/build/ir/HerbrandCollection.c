// Lean compiler output
// Module: HerbrandCollection
// Imports: public import Init public meta import Init public import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__row(uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__row___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__proj___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__two(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__two___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__par(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__par___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__flip(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__flip___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__chain(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__chain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0(uint8_t v_isZero_1_, lean_object* v_x_2_, lean_object* v_t_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_4_ = lean_box(v_isZero_1_);
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v___x_4_);
lean_ctor_set(v___x_5_, 1, v_t_3_);
v___x_6_ = lean_apply_1(v_x_2_, v___x_5_);
v___x_7_ = lean_unbox(v___x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0___boxed(lean_object* v_isZero_8_, lean_object* v_x_9_, lean_object* v_t_10_){
_start:
{
uint8_t v_isZero_boxed_11_; uint8_t v_res_12_; lean_object* v_r_13_; 
v_isZero_boxed_11_ = lean_unbox(v_isZero_8_);
v_res_12_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0(v_isZero_boxed_11_, v_x_9_, v_t_10_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1(uint8_t v___x_14_, lean_object* v_x_15_, lean_object* v_t_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_17_ = lean_box(v___x_14_);
v___x_18_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
lean_ctor_set(v___x_18_, 1, v_t_16_);
v___x_19_ = lean_apply_1(v_x_15_, v___x_18_);
v___x_20_ = lean_unbox(v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1___boxed(lean_object* v___x_21_, lean_object* v_x_22_, lean_object* v_t_23_){
_start:
{
uint8_t v___x_113__boxed_24_; uint8_t v_res_25_; lean_object* v_r_26_; 
v___x_113__boxed_24_ = lean_unbox(v___x_21_);
v_res_25_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1(v___x_113__boxed_24_, v_x_22_, v_t_23_);
v_r_26_ = lean_box(v_res_25_);
return v_r_26_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(lean_object* v_x_27_, lean_object* v_x_28_){
_start:
{
lean_object* v_zero_29_; uint8_t v_isZero_30_; 
v_zero_29_ = lean_unsigned_to_nat(0u);
v_isZero_30_ = lean_nat_dec_eq(v_x_27_, v_zero_29_);
if (v_isZero_30_ == 1)
{
lean_object* v___x_31_; 
lean_dec_ref(v_x_28_);
v___x_31_ = lean_box(0);
return v___x_31_;
}
else
{
lean_object* v___x_32_; lean_object* v___f_33_; lean_object* v_one_34_; lean_object* v_n_35_; lean_object* v_s_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_32_ = lean_box(v_isZero_30_);
lean_inc_ref_n(v_x_28_, 2);
v___f_33_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__0___boxed), 3, 2);
lean_closure_set(v___f_33_, 0, v___x_32_);
lean_closure_set(v___f_33_, 1, v_x_28_);
v_one_34_ = lean_unsigned_to_nat(1u);
v_n_35_ = lean_nat_sub(v_x_27_, v_one_34_);
v_s_36_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(v_n_35_, v___f_33_);
v___x_37_ = lean_box(v_isZero_30_);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v_s_36_);
lean_inc_ref(v___x_38_);
v___x_39_ = lean_apply_1(v_x_28_, v___x_38_);
v___x_40_ = lean_unbox(v___x_39_);
if (v___x_40_ == 0)
{
uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___f_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
lean_dec_ref_known(v___x_38_, 2);
v___x_41_ = 1;
v___x_42_ = lean_box(v___x_41_);
v___f_43_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___lam__1___boxed), 3, 2);
lean_closure_set(v___f_43_, 0, v___x_42_);
lean_closure_set(v___f_43_, 1, v_x_28_);
v___x_44_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(v_n_35_, v___f_43_);
lean_dec(v_n_35_);
v___x_45_ = lean_box(v___x_41_);
v___x_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
lean_ctor_set(v___x_46_, 1, v___x_44_);
return v___x_46_;
}
else
{
lean_dec(v_n_35_);
lean_dec_ref(v_x_28_);
return v___x_38_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__fill___boxed(lean_object* v_x_47_, lean_object* v_x_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(v_x_47_, v_x_48_);
lean_dec(v_x_47_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___redArg(lean_object* v_x_50_, lean_object* v_x_51_, lean_object* v_h__1_52_, lean_object* v_h__2_53_){
_start:
{
lean_object* v_zero_54_; uint8_t v_isZero_55_; 
v_zero_54_ = lean_unsigned_to_nat(0u);
v_isZero_55_ = lean_nat_dec_eq(v_x_50_, v_zero_54_);
if (v_isZero_55_ == 1)
{
lean_object* v___x_56_; 
lean_dec(v_h__2_53_);
v___x_56_ = lean_apply_1(v_h__1_52_, v_x_51_);
return v___x_56_;
}
else
{
lean_object* v_one_57_; lean_object* v_n_58_; lean_object* v___x_59_; 
lean_dec(v_h__1_52_);
v_one_57_ = lean_unsigned_to_nat(1u);
v_n_58_ = lean_nat_sub(v_x_50_, v_one_57_);
v___x_59_ = lean_apply_2(v_h__2_53_, v_n_58_, v_x_51_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___redArg___boxed(lean_object* v_x_60_, lean_object* v_x_61_, lean_object* v_h__1_62_, lean_object* v_h__2_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___redArg(v_x_60_, v_x_61_, v_h__1_62_, v_h__2_63_);
lean_dec(v_x_60_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter(lean_object* v_motive_65_, lean_object* v_x_66_, lean_object* v_x_67_, lean_object* v_h__1_68_, lean_object* v_h__2_69_){
_start:
{
lean_object* v_zero_70_; uint8_t v_isZero_71_; 
v_zero_70_ = lean_unsigned_to_nat(0u);
v_isZero_71_ = lean_nat_dec_eq(v_x_66_, v_zero_70_);
if (v_isZero_71_ == 1)
{
lean_object* v___x_72_; 
lean_dec(v_h__2_69_);
v___x_72_ = lean_apply_1(v_h__1_68_, v_x_67_);
return v___x_72_;
}
else
{
lean_object* v_one_73_; lean_object* v_n_74_; lean_object* v___x_75_; 
lean_dec(v_h__1_68_);
v_one_73_ = lean_unsigned_to_nat(1u);
v_n_74_ = lean_nat_sub(v_x_66_, v_one_73_);
v___x_75_ = lean_apply_2(v_h__2_69_, v_n_74_, v_x_67_);
return v___x_75_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter___boxed(lean_object* v_motive_76_, lean_object* v_x_77_, lean_object* v_x_78_, lean_object* v_h__1_79_, lean_object* v_h__2_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = lp_herbrandCollectionNotes___private_HerbrandCollection_0__HerbrandCollection_hc__fill_match__1_splitter(v_motive_76_, v_x_77_, v_x_78_, v_h__1_79_, v_h__2_80_);
lean_dec(v_x_77_);
return v_res_81_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__row(uint8_t v_ha_82_, uint8_t v_hu_83_, uint8_t v_ia_84_, uint8_t v_wb_85_, uint8_t v_iw_86_){
_start:
{
if (v_ha_82_ == 0)
{
goto v___jp_87_;
}
else
{
if (v_hu_83_ == 0)
{
return v_ha_82_;
}
else
{
goto v___jp_87_;
}
}
v___jp_87_:
{
if (v_ia_84_ == 0)
{
uint8_t v___x_88_; 
v___x_88_ = 1;
return v___x_88_;
}
else
{
if (v_wb_85_ == 0)
{
return v_wb_85_;
}
else
{
return v_iw_86_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__row___boxed(lean_object* v_ha_89_, lean_object* v_hu_90_, lean_object* v_ia_91_, lean_object* v_wb_92_, lean_object* v_iw_93_){
_start:
{
uint8_t v_ha_boxed_94_; uint8_t v_hu_boxed_95_; uint8_t v_ia_boxed_96_; uint8_t v_wb_boxed_97_; uint8_t v_iw_boxed_98_; uint8_t v_res_99_; lean_object* v_r_100_; 
v_ha_boxed_94_ = lean_unbox(v_ha_89_);
v_hu_boxed_95_ = lean_unbox(v_hu_90_);
v_ia_boxed_96_ = lean_unbox(v_ia_91_);
v_wb_boxed_97_ = lean_unbox(v_wb_92_);
v_iw_boxed_98_ = lean_unbox(v_iw_93_);
v_res_99_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__row(v_ha_boxed_94_, v_hu_boxed_95_, v_ia_boxed_96_, v_wb_boxed_97_, v_iw_boxed_98_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(lean_object* v_n_101_, lean_object* v_f_102_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; uint8_t v___x_105_; 
lean_inc_ref(v_f_102_);
v___x_103_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__fill(v_n_101_, v_f_102_);
v___x_104_ = lean_apply_1(v_f_102_, v___x_103_);
v___x_105_ = lean_unbox(v___x_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__proj___boxed(lean_object* v_n_106_, lean_object* v_f_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(v_n_106_, v_f_107_);
lean_dec(v_n_106_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0(lean_object* v_f_110_, lean_object* v_a_111_, lean_object* v_t_112_){
_start:
{
lean_object* v_fst_113_; lean_object* v_snd_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_fst_113_ = lean_ctor_get(v_t_112_, 0);
lean_inc(v_fst_113_);
v_snd_114_ = lean_ctor_get(v_t_112_, 1);
lean_inc(v_snd_114_);
lean_dec_ref(v_t_112_);
v___x_115_ = lean_apply_3(v_f_110_, v_a_111_, v_fst_113_, v_snd_114_);
v___x_116_ = lean_unbox(v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0___boxed(lean_object* v_f_117_, lean_object* v_a_118_, lean_object* v_t_119_){
_start:
{
uint8_t v_res_120_; lean_object* v_r_121_; 
v_res_120_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0(v_f_117_, v_a_118_, v_t_119_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1(lean_object* v_f_122_, lean_object* v_n_123_, uint8_t v_e_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___f_126_; lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
lean_inc(v_a_125_);
lean_inc_ref(v_f_122_);
v___f_126_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__0___boxed), 3, 2);
lean_closure_set(v___f_126_, 0, v_f_122_);
lean_closure_set(v___f_126_, 1, v_a_125_);
v___x_127_ = lean_unsigned_to_nat(1u);
v___x_128_ = lean_nat_add(v_n_123_, v___x_127_);
v___x_129_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(v___x_128_, v___f_126_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
lean_dec(v_a_125_);
lean_dec_ref(v_f_122_);
return v___x_129_;
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_130_ = lean_box(v_e_124_);
v___x_131_ = lean_apply_2(v_f_122_, v_a_125_, v___x_130_);
v___x_132_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(v_n_123_, v___x_131_);
if (v___x_132_ == 0)
{
return v___x_129_;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1___boxed(lean_object* v_f_134_, lean_object* v_n_135_, lean_object* v_e_136_, lean_object* v_a_137_){
_start:
{
uint8_t v_e_boxed_138_; uint8_t v_res_139_; lean_object* v_r_140_; 
v_e_boxed_138_ = lean_unbox(v_e_136_);
v_res_139_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1(v_f_134_, v_n_135_, v_e_boxed_138_, v_a_137_);
lean_dec(v_n_135_);
v_r_140_ = lean_box(v_res_139_);
return v_r_140_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__retain(lean_object* v_k_141_, lean_object* v_n_142_, lean_object* v_f_143_, uint8_t v_e_144_){
_start:
{
lean_object* v___x_145_; lean_object* v___f_146_; uint8_t v___x_147_; 
v___x_145_ = lean_box(v_e_144_);
v___f_146_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___lam__1___boxed), 4, 3);
lean_closure_set(v___f_146_, 0, v_f_143_);
lean_closure_set(v___f_146_, 1, v_n_142_);
lean_closure_set(v___f_146_, 2, v___x_145_);
v___x_147_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__proj(v_k_141_, v___f_146_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
v___x_148_ = 1;
return v___x_148_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__retain___boxed(lean_object* v_k_150_, lean_object* v_n_151_, lean_object* v_f_152_, lean_object* v_e_153_){
_start:
{
uint8_t v_e_boxed_154_; uint8_t v_res_155_; lean_object* v_r_156_; 
v_e_boxed_154_ = lean_unbox(v_e_153_);
v_res_155_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__retain(v_k_150_, v_n_151_, v_f_152_, v_e_boxed_154_);
lean_dec(v_k_150_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__two(uint8_t v_q_157_, uint8_t v_h_158_, uint8_t v_p_159_, uint8_t v_r_160_, lean_object* v_s_161_){
_start:
{
lean_object* v_snd_162_; lean_object* v_snd_163_; lean_object* v_fst_164_; lean_object* v_fst_165_; lean_object* v_fst_166_; uint8_t v___x_167_; uint8_t v___y_169_; uint8_t v___y_174_; uint8_t v___y_179_; uint8_t v___y_184_; 
v_snd_162_ = lean_ctor_get(v_s_161_, 1);
v_snd_163_ = lean_ctor_get(v_snd_162_, 1);
v_fst_164_ = lean_ctor_get(v_s_161_, 0);
v_fst_165_ = lean_ctor_get(v_snd_162_, 0);
v_fst_166_ = lean_ctor_get(v_snd_163_, 0);
v___x_167_ = 1;
if (v_q_157_ == 0)
{
uint8_t v___x_192_; 
v___x_192_ = lean_unbox(v_fst_165_);
v___y_184_ = v___x_192_;
goto v___jp_183_;
}
else
{
uint8_t v___x_193_; 
v___x_193_ = lean_unbox(v_fst_164_);
v___y_184_ = v___x_193_;
goto v___jp_183_;
}
v___jp_168_:
{
uint8_t v___x_170_; 
v___x_170_ = lean_unbox(v_fst_165_);
if (v___x_170_ == 0)
{
return v___x_167_;
}
else
{
uint8_t v___x_171_; 
v___x_171_ = lean_unbox(v_fst_166_);
if (v___x_171_ == 0)
{
if (v_r_160_ == 0)
{
return v___y_169_;
}
else
{
uint8_t v___x_172_; 
v___x_172_ = lean_unbox(v_fst_166_);
return v___x_172_;
}
}
else
{
return v_r_160_;
}
}
}
v___jp_173_:
{
uint8_t v___x_175_; 
v___x_175_ = lean_unbox(v_fst_164_);
if (v___x_175_ == 0)
{
v___y_169_ = v___y_174_;
goto v___jp_168_;
}
else
{
uint8_t v___x_176_; 
v___x_176_ = lean_unbox(v_fst_166_);
if (v___x_176_ == 0)
{
if (v_p_159_ == 0)
{
v___y_169_ = v___y_174_;
goto v___jp_168_;
}
else
{
uint8_t v___x_177_; 
v___x_177_ = lean_unbox(v_fst_166_);
return v___x_177_;
}
}
else
{
if (v_p_159_ == 0)
{
return v_p_159_;
}
else
{
v___y_169_ = v___y_174_;
goto v___jp_168_;
}
}
}
}
v___jp_178_:
{
if (v___y_179_ == 0)
{
return v___y_179_;
}
else
{
uint8_t v___x_180_; 
v___x_180_ = lean_unbox(v_fst_164_);
if (v___x_180_ == 0)
{
v___y_174_ = v___y_179_;
goto v___jp_173_;
}
else
{
uint8_t v___x_181_; 
v___x_181_ = lean_unbox(v_fst_165_);
if (v___x_181_ == 0)
{
v___y_174_ = v___y_179_;
goto v___jp_173_;
}
else
{
uint8_t v___x_182_; 
v___x_182_ = 0;
return v___x_182_;
}
}
}
}
v___jp_183_:
{
uint8_t v___x_185_; uint8_t v___x_186_; 
v___x_185_ = lean_unbox(v_fst_166_);
v___x_186_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__row(v_h_158_, v_q_157_, v___x_167_, v___x_185_, v___y_184_);
if (v___x_186_ == 0)
{
v___y_179_ = v___x_186_;
goto v___jp_178_;
}
else
{
if (v_q_157_ == 0)
{
uint8_t v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_unbox(v_fst_166_);
v___x_188_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__row(v_h_158_, v___x_186_, v___x_167_, v___x_187_, v___y_184_);
v___y_179_ = v___x_188_;
goto v___jp_178_;
}
else
{
uint8_t v___x_189_; uint8_t v___x_190_; uint8_t v___x_191_; 
v___x_189_ = 0;
v___x_190_ = lean_unbox(v_fst_166_);
v___x_191_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__row(v_h_158_, v___x_189_, v___x_167_, v___x_190_, v___y_184_);
v___y_179_ = v___x_191_;
goto v___jp_178_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__two___boxed(lean_object* v_q_194_, lean_object* v_h_195_, lean_object* v_p_196_, lean_object* v_r_197_, lean_object* v_s_198_){
_start:
{
uint8_t v_q_boxed_199_; uint8_t v_h_boxed_200_; uint8_t v_p_boxed_201_; uint8_t v_r_boxed_202_; uint8_t v_res_203_; lean_object* v_r_204_; 
v_q_boxed_199_ = lean_unbox(v_q_194_);
v_h_boxed_200_ = lean_unbox(v_h_195_);
v_p_boxed_201_ = lean_unbox(v_p_196_);
v_r_boxed_202_ = lean_unbox(v_r_197_);
v_res_203_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__two(v_q_boxed_199_, v_h_boxed_200_, v_p_boxed_201_, v_r_boxed_202_, v_s_198_);
lean_dec_ref(v_s_198_);
v_r_204_ = lean_box(v_res_203_);
return v_r_204_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__par(lean_object* v_x_205_, lean_object* v_x_206_){
_start:
{
lean_object* v_zero_207_; uint8_t v_isZero_208_; 
v_zero_207_ = lean_unsigned_to_nat(0u);
v_isZero_208_ = lean_nat_dec_eq(v_x_205_, v_zero_207_);
if (v_isZero_208_ == 1)
{
uint8_t v___x_209_; 
v___x_209_ = 0;
return v___x_209_;
}
else
{
lean_object* v_fst_210_; lean_object* v_snd_211_; lean_object* v_one_212_; lean_object* v_n_213_; uint8_t v___x_214_; uint8_t v___x_215_; 
v_fst_210_ = lean_ctor_get(v_x_206_, 0);
v_snd_211_ = lean_ctor_get(v_x_206_, 1);
v_one_212_ = lean_unsigned_to_nat(1u);
v_n_213_ = lean_nat_sub(v_x_205_, v_one_212_);
v___x_214_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__par(v_n_213_, v_snd_211_);
lean_dec(v_n_213_);
v___x_215_ = lean_unbox(v_fst_210_);
if (v___x_215_ == 0)
{
return v___x_214_;
}
else
{
if (v___x_214_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = lean_unbox(v_fst_210_);
return v___x_216_;
}
else
{
return v_isZero_208_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__par___boxed(lean_object* v_x_217_, lean_object* v_x_218_){
_start:
{
uint8_t v_res_219_; lean_object* v_r_220_; 
v_res_219_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__par(v_x_217_, v_x_218_);
lean_dec(v_x_218_);
lean_dec(v_x_217_);
v_r_220_ = lean_box(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__flip(lean_object* v_x_221_, lean_object* v_x_222_, lean_object* v_x_223_){
_start:
{
lean_object* v_zero_224_; uint8_t v_isZero_225_; uint8_t v_isZero_226_; 
v_zero_224_ = lean_unsigned_to_nat(0u);
v_isZero_225_ = lean_nat_dec_eq(v_x_221_, v_zero_224_);
v_isZero_226_ = lean_nat_dec_eq(v_x_222_, v_zero_224_);
if (v_isZero_226_ == 1)
{
lean_object* v_fst_227_; uint8_t v___x_228_; 
v_fst_227_ = lean_ctor_get(v_x_223_, 0);
v___x_228_ = lean_unbox(v_fst_227_);
if (v___x_228_ == 0)
{
lean_object* v_snd_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_237_; 
v_snd_229_ = lean_ctor_get(v_x_223_, 1);
v_isSharedCheck_237_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_237_ == 0)
{
lean_object* v_unused_238_; 
v_unused_238_ = lean_ctor_get(v_x_223_, 0);
lean_dec(v_unused_238_);
v___x_231_ = v_x_223_;
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_snd_229_);
lean_dec(v_x_223_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_233_; lean_object* v___x_235_; 
v___x_233_ = lean_box(v_isZero_226_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v___x_233_);
v___x_235_ = v___x_231_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_snd_229_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
else
{
lean_object* v_snd_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_247_; 
v_snd_239_ = lean_ctor_get(v_x_223_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_247_ == 0)
{
lean_object* v_unused_248_; 
v_unused_248_ = lean_ctor_get(v_x_223_, 0);
lean_dec(v_unused_248_);
v___x_241_ = v_x_223_;
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_snd_239_);
lean_dec(v_x_223_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_247_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_box(v_isZero_225_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_243_);
v___x_245_ = v___x_241_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_snd_239_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
else
{
lean_object* v_fst_249_; lean_object* v_snd_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_261_; 
v_fst_249_ = lean_ctor_get(v_x_223_, 0);
v_snd_250_ = lean_ctor_get(v_x_223_, 1);
v_isSharedCheck_261_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_261_ == 0)
{
v___x_252_ = v_x_223_;
v_isShared_253_ = v_isSharedCheck_261_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_snd_250_);
lean_inc(v_fst_249_);
lean_dec(v_x_223_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_261_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v_one_254_; lean_object* v_n_255_; lean_object* v_n_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v_one_254_ = lean_unsigned_to_nat(1u);
v_n_255_ = lean_nat_sub(v_x_221_, v_one_254_);
v_n_256_ = lean_nat_sub(v_x_222_, v_one_254_);
v___x_257_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__flip(v_n_255_, v_n_256_, v_snd_250_);
lean_dec(v_n_256_);
lean_dec(v_n_255_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v___x_257_);
v___x_259_ = v___x_252_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_fst_249_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v___x_257_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__flip___boxed(lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v_x_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__flip(v_x_262_, v_x_263_, v_x_264_);
lean_dec(v_x_263_);
lean_dec(v_x_262_);
return v_res_265_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandCollection_hc__chain(lean_object* v_x_266_, lean_object* v_x_267_, lean_object* v_x_268_, uint8_t v_x_269_, uint8_t v_x_270_){
_start:
{
lean_object* v_zero_271_; uint8_t v_isZero_272_; 
v_zero_271_ = lean_unsigned_to_nat(0u);
v_isZero_272_ = lean_nat_dec_eq(v_x_266_, v_zero_271_);
if (v_isZero_272_ == 1)
{
lean_dec(v_x_266_);
if (v_x_269_ == 0)
{
if (v_x_270_ == 0)
{
return v_isZero_272_;
}
else
{
return v_x_269_;
}
}
else
{
return v_x_270_;
}
}
else
{
lean_object* v_fst_273_; lean_object* v_snd_274_; lean_object* v_fst_275_; lean_object* v_snd_276_; lean_object* v_one_277_; lean_object* v_n_278_; uint8_t v___y_280_; 
v_fst_273_ = lean_ctor_get(v_x_267_, 0);
v_snd_274_ = lean_ctor_get(v_x_267_, 1);
v_fst_275_ = lean_ctor_get(v_x_268_, 0);
v_snd_276_ = lean_ctor_get(v_x_268_, 1);
v_one_277_ = lean_unsigned_to_nat(1u);
v_n_278_ = lean_nat_sub(v_x_266_, v_one_277_);
lean_dec(v_x_266_);
if (v_x_269_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = lean_unbox(v_fst_275_);
if (v___x_287_ == 0)
{
goto v___jp_283_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = lean_unbox(v_fst_273_);
v___y_280_ = v___x_288_;
goto v___jp_279_;
}
}
else
{
uint8_t v___x_289_; 
v___x_289_ = lean_unbox(v_fst_275_);
if (v___x_289_ == 0)
{
uint8_t v___x_290_; 
v___x_290_ = lean_unbox(v_fst_273_);
v___y_280_ = v___x_290_;
goto v___jp_279_;
}
else
{
goto v___jp_283_;
}
}
v___jp_279_:
{
if (v___y_280_ == 0)
{
lean_dec(v_n_278_);
return v___y_280_;
}
else
{
uint8_t v___x_281_; 
v___x_281_ = lean_unbox(v_fst_275_);
v_x_266_ = v_n_278_;
v_x_267_ = v_snd_274_;
v_x_268_ = v_snd_276_;
v_x_269_ = v___x_281_;
goto _start;
}
}
v___jp_283_:
{
uint8_t v___x_284_; 
v___x_284_ = lean_unbox(v_fst_273_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = lean_unbox(v_fst_275_);
v_x_266_ = v_n_278_;
v_x_267_ = v_snd_274_;
v_x_268_ = v_snd_276_;
v_x_269_ = v___x_285_;
goto _start;
}
else
{
v___y_280_ = v_isZero_272_;
goto v___jp_279_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandCollection_hc__chain___boxed(lean_object* v_x_291_, lean_object* v_x_292_, lean_object* v_x_293_, lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
uint8_t v_x_188__boxed_296_; uint8_t v_x_189__boxed_297_; uint8_t v_res_298_; lean_object* v_r_299_; 
v_x_188__boxed_296_ = lean_unbox(v_x_294_);
v_x_189__boxed_297_ = lean_unbox(v_x_295_);
v_res_298_ = lp_herbrandCollectionNotes_HerbrandCollection_hc__chain(v_x_291_, v_x_292_, v_x_293_, v_x_188__boxed_296_, v_x_189__boxed_297_);
lean_dec(v_x_293_);
lean_dec(v_x_292_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_herbrandCollectionNotes_HerbrandCollection(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
