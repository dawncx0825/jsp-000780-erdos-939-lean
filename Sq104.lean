import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq104 : run [6784652161, 6597500625, 6414247921, 6234839521] es = true := by decide +kernel
end SqLite
