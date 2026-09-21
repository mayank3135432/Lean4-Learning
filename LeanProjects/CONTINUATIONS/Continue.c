// Lean compiler output
// Module: Continue
// Imports: public import Init public meta import Init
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fact(lean_object*);
LEAN_EXPORT lean_object* l_fact___boxed(lean_object*);
LEAN_EXPORT lean_object* l_fact__k___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fact__k___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fact__k(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_top__k(lean_object*);
LEAN_EXPORT lean_object* l_top__k___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorIdx___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorIdx___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorIdx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorIdx___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_TopK_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_TopK_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_CloK_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Cont_CloK_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_apply__k___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_apply__k(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_better__fact___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_better__fact___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_better__fact(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__apply__k_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Continue_0__apply__k_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fact(lean_object* v_n_1_){
_start:
{
lean_object* v_zero_2_; uint8_t v_isZero_3_; 
v_zero_2_ = lean_unsigned_to_nat(0u);
v_isZero_3_ = lean_nat_dec_eq(v_n_1_, v_zero_2_);
if (v_isZero_3_ == 1)
{
lean_object* v___x_4_; 
v___x_4_ = lean_unsigned_to_nat(1u);
return v___x_4_;
}
else
{
lean_object* v_one_5_; lean_object* v_n_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v_one_5_ = lean_unsigned_to_nat(1u);
v_n_6_ = lean_nat_sub(v_n_1_, v_one_5_);
v___x_7_ = l_fact(v_n_6_);
lean_dec(v_n_6_);
v___x_8_ = lean_nat_mul(v_n_1_, v___x_7_);
lean_dec(v___x_7_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_fact___boxed(lean_object* v_n_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_fact(v_n_9_);
lean_dec(v_n_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_fact__k___lam__0(lean_object* v_n_11_, lean_object* v_k_12_, lean_object* v_v_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_nat_mul(v_n_11_, v_v_13_);
v___x_15_ = lean_apply_1(v_k_12_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_fact__k___lam__0___boxed(lean_object* v_n_16_, lean_object* v_k_17_, lean_object* v_v_18_){
_start:
{
lean_object* v_res_19_; 
v_res_19_ = l_fact__k___lam__0(v_n_16_, v_k_17_, v_v_18_);
lean_dec(v_v_18_);
lean_dec(v_n_16_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* l_fact__k(lean_object* v_n_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_zero_22_; uint8_t v_isZero_23_; 
v_zero_22_ = lean_unsigned_to_nat(0u);
v_isZero_23_ = lean_nat_dec_eq(v_n_20_, v_zero_22_);
if (v_isZero_23_ == 1)
{
lean_object* v___x_24_; lean_object* v___x_25_; 
lean_dec(v_n_20_);
v___x_24_ = lean_unsigned_to_nat(1u);
v___x_25_ = lean_apply_1(v_k_21_, v___x_24_);
return v___x_25_;
}
else
{
lean_object* v___f_26_; lean_object* v_one_27_; lean_object* v_n_28_; 
lean_inc(v_n_20_);
v___f_26_ = lean_alloc_closure((void*)(l_fact__k___lam__0___boxed), 3, 2);
lean_closure_set(v___f_26_, 0, v_n_20_);
lean_closure_set(v___f_26_, 1, v_k_21_);
v_one_27_ = lean_unsigned_to_nat(1u);
v_n_28_ = lean_nat_sub(v_n_20_, v_one_27_);
lean_dec(v_n_20_);
v_n_20_ = v_n_28_;
v_k_21_ = v___f_26_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_top__k(lean_object* v_v_30_){
_start:
{
lean_inc(v_v_30_);
return v_v_30_;
}
}
LEAN_EXPORT lean_object* l_top__k___boxed(lean_object* v_v_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_top__k(v_v_31_);
lean_dec(v_v_31_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Cont_ctorIdx___redArg(lean_object* v_x_33_){
_start:
{
if (lean_obj_tag(v_x_33_) == 0)
{
lean_object* v___x_34_; 
v___x_34_ = lean_unsigned_to_nat(0u);
return v___x_34_;
}
else
{
lean_object* v___x_35_; 
v___x_35_ = lean_unsigned_to_nat(1u);
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Cont_ctorIdx___redArg___boxed(lean_object* v_x_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Cont_ctorIdx___redArg(v_x_36_);
lean_dec(v_x_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Cont_ctorIdx(lean_object* v_00_u03b1_38_, lean_object* v_x_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Cont_ctorIdx___redArg(v_x_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Cont_ctorIdx___boxed(lean_object* v_00_u03b1_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Cont_ctorIdx(v_00_u03b1_41_, v_x_42_);
lean_dec(v_x_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Cont_ctorElim___redArg(lean_object* v_t_44_, lean_object* v_k_45_){
_start:
{
if (lean_obj_tag(v_t_44_) == 0)
{
return v_k_45_;
}
else
{
lean_object* v_a_46_; lean_object* v_a_47_; lean_object* v___x_48_; 
v_a_46_ = lean_ctor_get(v_t_44_, 0);
lean_inc(v_a_46_);
v_a_47_ = lean_ctor_get(v_t_44_, 1);
lean_inc(v_a_47_);
lean_dec_ref_known(v_t_44_, 2);
v___x_48_ = lean_apply_2(v_k_45_, v_a_46_, v_a_47_);
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l_Cont_ctorElim(lean_object* v_00_u03b1_49_, lean_object* v_motive_50_, lean_object* v_ctorIdx_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_k_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Cont_ctorElim___redArg(v_t_52_, v_k_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Cont_ctorElim___boxed(lean_object* v_00_u03b1_56_, lean_object* v_motive_57_, lean_object* v_ctorIdx_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_k_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Cont_ctorElim(v_00_u03b1_56_, v_motive_57_, v_ctorIdx_58_, v_t_59_, v_h_60_, v_k_61_);
lean_dec(v_ctorIdx_58_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Cont_TopK_elim___redArg(lean_object* v_t_63_, lean_object* v_TopK_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Cont_ctorElim___redArg(v_t_63_, v_TopK_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Cont_TopK_elim(lean_object* v_00_u03b1_66_, lean_object* v_motive_67_, lean_object* v_t_68_, lean_object* v_h_69_, lean_object* v_TopK_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Cont_ctorElim___redArg(v_t_68_, v_TopK_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Cont_CloK_elim___redArg(lean_object* v_t_72_, lean_object* v_CloK_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Cont_ctorElim___redArg(v_t_72_, v_CloK_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Cont_CloK_elim(lean_object* v_00_u03b1_75_, lean_object* v_motive_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_CloK_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Cont_ctorElim___redArg(v_t_77_, v_CloK_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_apply__k___redArg(lean_object* v_k_81_, lean_object* v_v_82_){
_start:
{
if (lean_obj_tag(v_k_81_) == 0)
{
return v_v_82_;
}
else
{
lean_object* v_a_83_; lean_object* v_a_84_; lean_object* v___x_85_; 
v_a_83_ = lean_ctor_get(v_k_81_, 0);
lean_inc(v_a_83_);
v_a_84_ = lean_ctor_get(v_k_81_, 1);
lean_inc(v_a_84_);
lean_dec_ref_known(v_k_81_, 2);
v___x_85_ = lean_apply_1(v_a_83_, v_v_82_);
v_k_81_ = v_a_84_;
v_v_82_ = v___x_85_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_apply__k(lean_object* v_00_u03b1_87_, lean_object* v_k_88_, lean_object* v_v_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_apply__k___redArg(v_k_88_, v_v_89_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_better__fact___lam__0(lean_object* v_n_91_, lean_object* v_v_92_){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = lean_nat_mul(v_n_91_, v_v_92_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_better__fact___lam__0___boxed(lean_object* v_n_94_, lean_object* v_v_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_better__fact___lam__0(v_n_94_, v_v_95_);
lean_dec(v_v_95_);
lean_dec(v_n_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_better__fact(lean_object* v_n_97_, lean_object* v_k_98_){
_start:
{
lean_object* v_zero_99_; uint8_t v_isZero_100_; 
v_zero_99_ = lean_unsigned_to_nat(0u);
v_isZero_100_ = lean_nat_dec_eq(v_n_97_, v_zero_99_);
if (v_isZero_100_ == 1)
{
lean_object* v___x_101_; lean_object* v___x_102_; 
lean_dec(v_n_97_);
v___x_101_ = lean_unsigned_to_nat(1u);
v___x_102_ = l_apply__k___redArg(v_k_98_, v___x_101_);
return v___x_102_;
}
else
{
lean_object* v___f_103_; lean_object* v_one_104_; lean_object* v_n_105_; lean_object* v___x_106_; 
lean_inc(v_n_97_);
v___f_103_ = lean_alloc_closure((void*)(l_better__fact___lam__0___boxed), 2, 1);
lean_closure_set(v___f_103_, 0, v_n_97_);
v_one_104_ = lean_unsigned_to_nat(1u);
v_n_105_ = lean_nat_sub(v_n_97_, v_one_104_);
lean_dec(v_n_97_);
v___x_106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_106_, 0, v___f_103_);
lean_ctor_set(v___x_106_, 1, v_k_98_);
v_n_97_ = v_n_105_;
v_k_98_ = v___x_106_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___redArg(lean_object* v_n_108_, lean_object* v_h__1_109_, lean_object* v_h__2_110_){
_start:
{
lean_object* v_zero_111_; uint8_t v_isZero_112_; 
v_zero_111_ = lean_unsigned_to_nat(0u);
v_isZero_112_ = lean_nat_dec_eq(v_n_108_, v_zero_111_);
if (v_isZero_112_ == 1)
{
lean_object* v___x_113_; lean_object* v___x_114_; 
lean_dec(v_h__2_110_);
v___x_113_ = lean_box(0);
v___x_114_ = lean_apply_1(v_h__1_109_, v___x_113_);
return v___x_114_;
}
else
{
lean_object* v_one_115_; lean_object* v_n_116_; lean_object* v___x_117_; 
lean_dec(v_h__1_109_);
v_one_115_ = lean_unsigned_to_nat(1u);
v_n_116_ = lean_nat_sub(v_n_108_, v_one_115_);
v___x_117_ = lean_apply_1(v_h__2_110_, v_n_116_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___redArg___boxed(lean_object* v_n_118_, lean_object* v_h__1_119_, lean_object* v_h__2_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l___private_Continue_0__fact_match__1_splitter___redArg(v_n_118_, v_h__1_119_, v_h__2_120_);
lean_dec(v_n_118_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter(lean_object* v_motive_122_, lean_object* v_n_123_, lean_object* v_h__1_124_, lean_object* v_h__2_125_){
_start:
{
lean_object* v_zero_126_; uint8_t v_isZero_127_; 
v_zero_126_ = lean_unsigned_to_nat(0u);
v_isZero_127_ = lean_nat_dec_eq(v_n_123_, v_zero_126_);
if (v_isZero_127_ == 1)
{
lean_object* v___x_128_; lean_object* v___x_129_; 
lean_dec(v_h__2_125_);
v___x_128_ = lean_box(0);
v___x_129_ = lean_apply_1(v_h__1_124_, v___x_128_);
return v___x_129_;
}
else
{
lean_object* v_one_130_; lean_object* v_n_131_; lean_object* v___x_132_; 
lean_dec(v_h__1_124_);
v_one_130_ = lean_unsigned_to_nat(1u);
v_n_131_ = lean_nat_sub(v_n_123_, v_one_130_);
v___x_132_ = lean_apply_1(v_h__2_125_, v_n_131_);
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__fact_match__1_splitter___boxed(lean_object* v_motive_133_, lean_object* v_n_134_, lean_object* v_h__1_135_, lean_object* v_h__2_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Continue_0__fact_match__1_splitter(v_motive_133_, v_n_134_, v_h__1_135_, v_h__2_136_);
lean_dec(v_n_134_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__apply__k_match__1_splitter___redArg(lean_object* v_k_138_, lean_object* v_h__1_139_, lean_object* v_h__2_140_){
_start:
{
if (lean_obj_tag(v_k_138_) == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
lean_dec(v_h__2_140_);
v___x_141_ = lean_box(0);
v___x_142_ = lean_apply_1(v_h__1_139_, v___x_141_);
return v___x_142_;
}
else
{
lean_object* v_a_143_; lean_object* v_a_144_; lean_object* v___x_145_; 
lean_dec(v_h__1_139_);
v_a_143_ = lean_ctor_get(v_k_138_, 0);
lean_inc(v_a_143_);
v_a_144_ = lean_ctor_get(v_k_138_, 1);
lean_inc(v_a_144_);
lean_dec_ref_known(v_k_138_, 2);
v___x_145_ = lean_apply_2(v_h__2_140_, v_a_143_, v_a_144_);
return v___x_145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Continue_0__apply__k_match__1_splitter(lean_object* v_00_u03b1_146_, lean_object* v_motive_147_, lean_object* v_k_148_, lean_object* v_h__1_149_, lean_object* v_h__2_150_){
_start:
{
if (lean_obj_tag(v_k_148_) == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_dec(v_h__2_150_);
v___x_151_ = lean_box(0);
v___x_152_ = lean_apply_1(v_h__1_149_, v___x_151_);
return v___x_152_;
}
else
{
lean_object* v_a_153_; lean_object* v_a_154_; lean_object* v___x_155_; 
lean_dec(v_h__1_149_);
v_a_153_ = lean_ctor_get(v_k_148_, 0);
lean_inc(v_a_153_);
v_a_154_ = lean_ctor_get(v_k_148_, 1);
lean_inc(v_a_154_);
lean_dec_ref_known(v_k_148_, 2);
v___x_155_ = lean_apply_2(v_h__2_150_, v_a_153_, v_a_154_);
return v___x_155_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Continue(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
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
