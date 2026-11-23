import ThomsonN10.StageB.CapCertSosData

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace ThomsonN10.StageB.CapCertSosSliceM8

open ThomsonN10.StageB.CapCertSosData

theorem kron_t_m8 : checkKronCapAtT (wForT (-8 : Int)) (-8 : Int) = true := by decide +kernel

end ThomsonN10.StageB.CapCertSosSliceM8
