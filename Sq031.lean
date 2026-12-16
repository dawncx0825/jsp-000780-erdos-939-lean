import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq031 : run [28588707, 15332135329, 9826162129, 5955980625] es = true := by decide +kernel
end SqLite
