import CertStep
namespace Erdos939.C62
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
def group33 : GridC := [(16807, 823543, 1539)]
theorem s33_1 : Good 16807 823543 1 769 := seg_good (by decide +kernel)
theorem s33_769 : Good 16807 823543 769 1537 := seg_good (by decide +kernel)
theorem s33_1537 : Good 16807 823543 1537 1539 := seg_good (by decide +kernel)
theorem covers33 : allC group33 := one_cert (complete_seg (stop := 1539) (by decide) (combine s33_1 (combine s33_769 s33_1537)))
#print axioms covers33
def group34 : GridC := [(7776, 279936, 2015)]
theorem s34_1 : Good 7776 279936 1 769 := seg_good (by decide +kernel)
theorem s34_769 : Good 7776 279936 769 1537 := seg_good (by decide +kernel)
theorem s34_1537 : Good 7776 279936 1537 2015 := seg_good (by decide +kernel)
theorem covers34 : allC group34 := one_cert (complete_seg (stop := 2015) (by decide) (combine s34_1 (combine s34_769 s34_1537)))
#print axioms covers34
def group35 : GridC := [(3125, 78125, 2772)]
theorem s35_1 : Good 3125 78125 1 769 := seg_good (by decide +kernel)
theorem s35_769 : Good 3125 78125 769 1537 := seg_good (by decide +kernel)
theorem s35_1537 : Good 3125 78125 1537 2305 := seg_good (by decide +kernel)
theorem s35_2305 : Good 3125 78125 2305 2772 := seg_good (by decide +kernel)
theorem covers35 : allC group35 := one_cert (complete_seg (stop := 2772) (by decide) (combine (combine s35_1 s35_769) (combine s35_1537 s35_2305)))
#print axioms covers35
def group36 : GridC := [(243, 2187, 6777)]
theorem s36_1 : Good 243 2187 1 769 := seg_good (by decide +kernel)
theorem s36_769 : Good 243 2187 769 1537 := seg_good (by decide +kernel)
theorem s36_1537 : Good 243 2187 1537 2305 := seg_good (by decide +kernel)
theorem s36_2305 : Good 243 2187 2305 3073 := seg_good (by decide +kernel)
theorem s36_3073 : Good 243 2187 3073 3841 := seg_good (by decide +kernel)
theorem s36_3841 : Good 243 2187 3841 4609 := seg_good (by decide +kernel)
theorem s36_4609 : Good 243 2187 4609 5377 := seg_good (by decide +kernel)
theorem s36_5377 : Good 243 2187 5377 6145 := seg_good (by decide +kernel)
theorem s36_6145 : Good 243 2187 6145 6777 := seg_good (by decide +kernel)
theorem covers36 : allC group36 := one_cert (complete_seg (stop := 6777) (by decide) (combine (combine (combine s36_1 s36_769) (combine s36_1537 s36_2305)) (combine (combine s36_3073 s36_3841) (combine s36_4609 (combine s36_5377 s36_6145)))))
#print axioms covers36
end Erdos939.C62
