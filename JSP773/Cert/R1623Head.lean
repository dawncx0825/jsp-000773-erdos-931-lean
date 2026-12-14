import JSP773.Cert.R1623Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open JSP773.Comp
theorem h1623 : headChk R0 46 NP QP = true := by decide +kernel
theorem qlen1623 : QP.length = 882 := by decide +kernel
theorem dlen1623 : (descs R0).length = 882 := by decide +kernel
