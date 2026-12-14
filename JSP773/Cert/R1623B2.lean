import JSP773.Cert.R1623Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open JSP773.Comp
theorem b1623_2 : blockChk2 R0 46 29 882 NP QP 196 98 = true := by decide +kernel
