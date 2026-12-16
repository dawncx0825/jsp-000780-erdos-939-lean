import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq041 : run [117406179, 7657689375, 992436543, 12252303] es = true := by decide +kernel
end SqLite
