import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq004 : run [2573571875, 16209796869, 200120949, 12057493063] es = true := by decide +kernel
end SqLite
