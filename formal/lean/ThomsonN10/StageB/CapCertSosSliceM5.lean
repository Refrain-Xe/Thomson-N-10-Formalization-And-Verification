import ThomsonN10.StageB.CapCertSosData

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace ThomsonN10.StageB.CapCertSosSliceM5

open ThomsonN10.StageB.CapCertSosData

theorem kron_t_m5 : checkKronCapAtT (wForT (-5 : Int)) (-5 : Int) = true := by decide +kernel

end ThomsonN10.StageB.CapCertSosSliceM5
