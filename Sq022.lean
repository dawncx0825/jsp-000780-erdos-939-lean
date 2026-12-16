import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq022 : run [4750104241, 3518743761, 2565726409, 1838265625] es = true := by decide +kernel
end SqLite
