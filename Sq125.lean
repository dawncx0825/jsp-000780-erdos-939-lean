import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq125 : run [200533921, 187388721, 174900625, 163047361] es = true := by decide +kernel
end SqLite
