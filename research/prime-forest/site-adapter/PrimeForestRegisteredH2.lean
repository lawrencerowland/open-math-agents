import PrimeForestDeskBound
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1

namespace PrimeForestSite

/-- In the exact registered H2, the remaining long-edge estimate may freely
assume our least-prime and repeated-prime cardinality bounds. -/
theorem registered_iff : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 ↔ restrictedH2 := by
  change (∀ B, ∃ C, underH2 B (fun _ _ Q => longBound C Q)) ↔ restrictedH2
  constructor
  · intro full B
    obtain ⟨C,h⟩ := full B
    refine ⟨C,?_⟩
    intro n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48 hthin hmin h8191 _h7933 _h16381 h19423 hsmall extra hfloor P Q terms hcount _
    exact h n hu _hns S hS hadm _hp _h4 h3 h5 h7 h19 _hres _h16 _h64 h31 h223 h607 h3967 h48
      hthin hmin h8191 _h7933 _h16381 h19423 hsmall hfloor hcount
  · intro restricted B
    obtain ⟨C,can⟩ := restricted B
    exact ⟨C,combine (desk_least B) can⟩

end PrimeForestSite

#print axioms PrimeForestSite.desk_least
#print axioms PrimeForestSite.registered_iff
