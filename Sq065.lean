import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq065 : run [4084101, 16245685539, 5945113699, 1547561875] es = true := by decide +kernel
end SqLite
