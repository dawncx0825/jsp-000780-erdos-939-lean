import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq003 : run [1578460851, 19487171, 12867859375, 600362847] es = true := by decide +kernel
end SqLite
