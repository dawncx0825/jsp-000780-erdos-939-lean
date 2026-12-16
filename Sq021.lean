import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq021 : run [177147, 2187, 10779215329, 6321363049] es = true := by decide +kernel
end SqLite
