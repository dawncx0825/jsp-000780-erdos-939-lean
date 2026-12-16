import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq093 : run [6940323, 3557763, 1594323, 583443] es = true := by decide +kernel
end SqLite
