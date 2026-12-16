import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq052 : run [16850581551, 15386239549, 14025517307, 12762815625] es = true := by decide +kernel
end SqLite
