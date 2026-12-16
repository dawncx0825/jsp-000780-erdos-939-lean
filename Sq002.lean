import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq002 : run [62748517, 14206147659, 4735382553, 12179481875] es = true := by decide +kernel
end SqLite
