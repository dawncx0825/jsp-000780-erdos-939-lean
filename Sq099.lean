import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq099 : run [11433811041, 11156640625, 10884540241, 10617447681] es = true := by decide +kernel
end SqLite
