import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq032 : run [3360173089, 1722499009, 771895089, 282475249] es = true := by decide +kernel
end SqLite
