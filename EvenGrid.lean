import EC0
import EC1
import EC2
import EC3
import EC4
import EC5
import EC6
namespace Erdos939.C62
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
def grid62 : GridC := (List.append (List.append (List.append (List.append (List.append group0 group1) (List.append group2 group3)) (List.append (List.append group4 group5) (List.append group6 (List.append group7 group8)))) (List.append (List.append (List.append group9 group10) (List.append group11 (List.append group12 group13))) (List.append (List.append group14 group15) (List.append group16 (List.append group17 group18))))) (List.append (List.append (List.append (List.append group19 group20) (List.append group21 (List.append group22 group23))) (List.append (List.append group24 group25) (List.append group26 (List.append group27 group28)))) (List.append (List.append (List.append group29 group30) (List.append group31 (List.append group32 group33))) (List.append (List.append group34 group35) (List.append group36 (List.append group37 group38))))))
theorem checked62 : allC grid62 := (app_cert (app_cert (app_cert (app_cert (app_cert covers0 covers1) (app_cert covers2 covers3)) (app_cert (app_cert covers4 covers5) (app_cert covers6 (app_cert covers7 covers8)))) (app_cert (app_cert (app_cert covers9 covers10) (app_cert covers11 (app_cert covers12 covers13))) (app_cert (app_cert covers14 covers15) (app_cert covers16 (app_cert covers17 covers18))))) (app_cert (app_cert (app_cert (app_cert covers19 covers20) (app_cert covers21 (app_cert covers22 covers23))) (app_cert (app_cert covers24 covers25) (app_cert covers26 (app_cert covers27 covers28)))) (app_cert (app_cert (app_cert covers29 covers30) (app_cert covers31 (app_cert covers32 covers33))) (app_cert (app_cert covers34 covers35) (app_cert covers36 (app_cert covers37 covers38))))))
#print axioms checked62
end Erdos939.C62
