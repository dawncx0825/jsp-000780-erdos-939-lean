import Fast
namespace SqLite
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
theorem sq064 : run [6436343, 9805926501, 2552563125, 330812181] es = true := by decide +kernel
end SqLite
