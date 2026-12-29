import ExactIntegration.TableComparison

/-!
# Square crossings in Table 1

The pairs below are outward response bounds at each shell, in increasing
order of squared radius. Each bracket is proved either by a polynomial
on the small-radius interval, by a continued fraction, or by the common
majorant at the last shells.
-/

noncomputable section
open Real Set
namespace Vortex.SingleTable
open Mills

local macro "shell_taylor " l:term:max h:term:max n:term:max r:term:max : tactic =>
  `(tactic| (
    apply byTaylor $l $h $r (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    apply ResponseRange.taylor $n (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]))

local macro "shell_fraction " n:term:max r:term:max : tactic =>
  `(tactic| (apply byFraction $n $r <;> norm_num [low,high,lower,Mills.step]))

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem b₂_row_zero : Rounded (b₂ 0) 1.748890786 := by
  apply second_criterion 0.0118619940224978 0.0118619940225095 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (1.000000000000000,1.000000000000000) (1.4142135623730,1.4142135623731) (2.0000000000,2.0000000000) (2.236067977,2.236067978)
      (2.82842,2.82843) (3.0000,3.0000) (3.162,3.163) (0,17)
      (1.074569931823541,1.074569931823542) (1.86120971820,1.86120971821) (2.1491398636,2.1491398637) (2.84304,2.84305)
      (3.2237,3.2238) (0,17) (0,17)
    · apply atZero (single 1 (by norm_num)) <;> norm_num
    · apply atZero (single 2 (by norm_num)) <;> norm_num
    · apply atZero (single 4 (by norm_num)) <;> norm_num
    · apply atZero (single 5 (by norm_num)) <;> norm_num
    · apply atZero (single 8 (by norm_num)) <;> norm_num
    · apply atZero (single 9 (by norm_num)) <;> norm_num
    · apply atZero (single 10 (by norm_num)) <;> norm_num
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · apply atZero first_tri <;> norm_num
    · apply atZero (tri_index 3 (by norm_num)) <;> norm_num
    · apply atZero (tri_index 4 (by norm_num)) <;> norm_num
    · apply atZero (tri_index 7 (by norm_num)) <;> norm_num
    · apply atZero (tri_index 9 (by norm_num)) <;> norm_num
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_0_2 : Rounded (b₂ 0.2) 1.887432097 := by
  apply second_criterion 0.0038963143349611 0.0038963143349746 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.286789952701457,0.286789952701458) (0.3742668445569,0.3742668445570) (0.4755761572,0.4755761573) (0.510308726,0.510308727)
      (0.58505,0.58506) (0.6038,0.6039) (0.620,0.621) (0,17)
      (0.303658209363709,0.303658209363710) (0.45363559896,0.45363559897) (0.4978813663,0.4978813664) (0.58669,0.58670)
      (0.6266,0.6267) (0,17) (0,17)
    · shell_taylor 0.20000000000000000 0.20000000000000000 13 (single 1 (by norm_num))
    · shell_taylor 0.28284271247461900 0.28284271247461901 13 (single 2 (by norm_num))
    · shell_taylor 0.40000000000000000 0.40000000000000000 13 (single 4 (by norm_num))
    · shell_taylor 0.44721359549995793 0.44721359549995794 13 (single 5 (by norm_num))
    · shell_taylor 0.56568542494923801 0.56568542494923802 13 (single 8 (by norm_num))
    · shell_taylor 0.60000000000000000 0.60000000000000000 13 (single 9 (by norm_num))
    · shell_taylor 0.63245553203367586 0.63245553203367587 13 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_taylor 0.21491398636470838 0.21491398636470839 13 first_tri
    · shell_taylor 0.37224194364083983 0.37224194364083984 13 (tri_index 3 (by norm_num))
    · shell_taylor 0.42982797272941676 0.42982797272941677 13 (tri_index 4 (by norm_num))
    · shell_taylor 0.56860896119054475 0.56860896119054476 13 (tri_index 7 (by norm_num))
    · shell_taylor 0.64474195909412515 0.64474195909412516 13 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_0_4 : Rounded (b₂ 0.4) 2.069503018 := by
  apply second_criterion 0.0071070480918066 0.0071070480918200 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.475576157274433,0.475576157274434) (0.5850509524737,0.5850509524738) (0.6935265782,0.6935265783) (0.726471588,0.726471589)
      (0.79046,0.79047) (0.8051,0.8052) (0.817,0.818) (0,17)
      (0.497881366312839,0.497881366312840) (0.67162405919,0.67162405920) (0.7149238901,0.7149238902) (0.79177,0.79178)
      (0.8222,0.8223) (0,17) (0,17)
    · shell_taylor 0.40000000000000000 0.40000000000000000 13 (single 1 (by norm_num))
    · shell_taylor 0.56568542494923801 0.56568542494923802 13 (single 2 (by norm_num))
    · shell_taylor 0.80000000000000000 0.80000000000000000 13 (single 4 (by norm_num))
    · shell_taylor 0.89442719099991587 0.89442719099991588 13 (single 5 (by norm_num))
    · shell_taylor 1.13137084989847603 1.13137084989847604 13 (single 8 (by norm_num))
    · shell_taylor 1.20000000000000000 1.20000000000000000 13 (single 9 (by norm_num))
    · shell_taylor 1.26491106406735173 1.26491106406735174 13 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_taylor 0.42982797272941676 0.42982797272941677 13 first_tri
    · shell_taylor 0.74448388728167967 0.74448388728167968 13 (tri_index 3 (by norm_num))
    · shell_taylor 0.85965594545883353 0.85965594545883354 13 (tri_index 4 (by norm_num))
    · shell_taylor 1.13721792238108950 1.13721792238108951 13 (tri_index 7 (by norm_num))
    · shell_taylor 1.28948391818825030 1.28948391818825031 13 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_0_8 : Rounded (b₂ 0.8) 2.517817658 := by
  apply second_criterion 0.0116831792218010 0.0116831792218180 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.693526578278933,0.693526578278934) (0.7904634595715,0.7904634595717) (0.8676600949,0.8676600950) (0.887677915,0.887677916)
      (0.92229,0.92230) (0.9294,0.9295) (0.935,0.936) (0,17)
      (0.714923890166009,0.714923890166011) (0.85349317877,0.85349317879) (0.8808354619,0.8808354621) (0.92294,0.92296)
      (0.9374,0.9376) (0,17) (0,17)
    · shell_taylor 0.80000000000000000 0.80000000000000000 15 (single 1 (by norm_num))
    · shell_taylor 1.13137084989847603 1.13137084989847604 17 (single 2 (by norm_num))
    · shell_taylor 1.60000000000000000 1.60000000000000000 20 (single 4 (by norm_num))
    · shell_taylor 1.78885438199983175 1.78885438199983176 21 (single 5 (by norm_num))
    · shell_taylor 2.26274169979695207 2.26274169979695208 22 (single 8 (by norm_num))
    · shell_fraction 3 (single 9 (by norm_num))
    · shell_fraction 2 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_taylor 0.85965594545883353 0.85965594545883354 15 first_tri
    · shell_taylor 1.48896777456335935 1.48896777456335936 19 (tri_index 3 (by norm_num))
    · shell_taylor 1.71931189091766707 1.71931189091766708 21 (tri_index 4 (by norm_num))
    · shell_taylor 2.27443584476217900 2.27443584476217901 22 (tri_index 7 (by norm_num))
    · shell_fraction 2 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_1_3 : Rounded (b₂ 1.3) 3.178457995 := by
  apply second_criterion 0.0150391123201160 0.0150391123201310 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.824076663890698,0.824076663890699) (0.8922267770152,0.8922267770153) (0.9383272193,0.9383272194) (0.949085482,0.949085483)
      (0.96651,0.96652) (0.9699,0.9700) (0.972,0.973) (0,17)
      (0.840098130973803,0.840098130973805) (0.93041407391,0.93041407393) (0.9454640225,0.9454640227) (0.96682,0.96683)
      (0.9736,0.9737) (0,17) (0,17)
    · shell_taylor 1.30000000000000000 1.30000000000000000 21 (single 1 (by norm_num))
    · shell_taylor 1.83847763108502356 1.83847763108502357 26 (single 2 (by norm_num))
    · shell_fraction 9 (single 4 (by norm_num))
    · shell_fraction 7 (single 5 (by norm_num))
    · shell_fraction 2 (single 8 (by norm_num))
    · shell_fraction 2 (single 9 (by norm_num))
    · shell_fraction 1 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_taylor 1.39694091137060449 1.39694091137060450 22 first_tri
    · shell_fraction 11 (tri_index 3 (by norm_num))
    · shell_fraction 8 (tri_index 4 (by norm_num))
    · shell_fraction 2 (tri_index 7 (by norm_num))
    · shell_fraction 2 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_2 : Rounded (b₂ 2) 4.212465132 := by
  apply second_criterion 0.0174577794875252 0.0174577794875415 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.905354099962348,0.905354099962350) (0.9466095316542,0.9466095316543) (0.9713008649,0.9713008651) (0.976674344,0.976674345)
      (0.98505,0.98506) (0.9866,0.9867) (0.987,0.988) (0,17)
      (0.915550288000381,0.915550288000383) (0.96725314413,0.96725314415) (0.9748823038,0.9748823039) (0.98520,0.98521)
      (0.9883,0.9884) (0,17) (0,17)
    · shell_taylor 2.00000000000000000 2.00000000000000000 31 (single 1 (by norm_num))
    · shell_fraction 12 (single 2 (by norm_num))
    · shell_fraction 5 (single 4 (by norm_num))
    · shell_fraction 4 (single 5 (by norm_num))
    · shell_fraction 2 (single 8 (by norm_num))
    · shell_fraction 1 (single 9 (by norm_num))
    · shell_fraction 1 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_taylor 2.14913986364708383 2.14913986364708385 33 first_tri
    · shell_fraction 7 (tri_index 3 (by norm_num))
    · shell_fraction 5 (tri_index 4 (by norm_num))
    · shell_fraction 2 (tri_index 7 (by norm_num))
    · shell_fraction 1 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_4 : Rounded (b₂ 4) 7.473777531 := by
  apply second_criterion 0.0196795494827232 0.0196795494827379 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.971300864958028,0.971300864958029) (0.9850557060634,0.9850557060635) (0.9923638187,0.9923638188) (0.993863677,0.993863679)
      (0.99613,0.99614) (0.9965,0.9966) (0.996,0.997) (0,17)
      (0.974882303817565,0.974882303817566) (0.99121267453,0.99121267454) (0.9933670674,0.9933670675) (0.99617,0.99618)
      (0.9970,0.9971) (0,17) (0,17)
    · shell_fraction 10 (single 1 (by norm_num))
    · shell_fraction 6 (single 2 (by norm_num))
    · shell_fraction 3 (single 4 (by norm_num))
    · shell_fraction 2 (single 5 (by norm_num))
    · shell_fraction 1 (single 8 (by norm_num))
    · shell_fraction 1 (single 9 (by norm_num))
    · shell_fraction 1 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_fraction 9 first_tri
    · shell_fraction 4 (tri_index 3 (by norm_num))
    · shell_fraction 3 (tri_index 4 (by norm_num))
    · shell_fraction 1 (tri_index 7 (by norm_num))
    · shell_fraction 1 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

theorem b₂_row_10 : Rounded (b₂ 10) 17.886834193 := by
  apply second_criterion 0.0205570998682358 0.0205570998682495 (by norm_num) (by norm_num)
  · apply difference_range (probe_bounded (by norm_num))
      (0.995073187824469,0.995073187824471) (0.9975185196367,0.9975185196368) (0.9987546584,0.9987546585) (0.999002985,0.999002986)
      (0.99937,0.99938) (0.9994,0.9995) (0.999,1.000) (0,17)
      (0.995724940673231,0.995724940673232) (0.99856282967,0.99856282968) (0.9989209649,0.9989209650) (0.99938,0.99939)
      (0.9995,0.9996) (0,17) (0,17)
    · shell_fraction 4 (single 1 (by norm_num))
    · shell_fraction 3 (single 2 (by norm_num))
    · shell_fraction 2 (single 4 (by norm_num))
    · shell_fraction 2 (single 5 (by norm_num))
    · shell_fraction 1 (single 8 (by norm_num))
    · shell_fraction 1 (single 9 (by norm_num))
    · shell_fraction 1 (single 10 (by norm_num))
    · exact loose (by norm_num) (single 13 (by norm_num)) (by norm_num)
    · shell_fraction 4 first_tri
    · shell_fraction 2 (tri_index 3 (by norm_num))
    · shell_fraction 2 (tri_index 4 (by norm_num))
    · shell_fraction 1 (tri_index 7 (by norm_num))
    · shell_fraction 1 (tri_index 9 (by norm_num))
    · exact loose (by norm_num) (tri_index 12 (by norm_num)) (by norm_num)
    · exact loose (by norm_num) (tri_index 13 (by norm_num)) (by norm_num)
    · norm_num [sqHead,triHead]
    · norm_num [sqHead,triHead]
  all_goals norm_num

end Vortex.SingleTable
