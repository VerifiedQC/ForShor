import ApproxQFT.Submission.FixtureLayout
import ForShor.ShorVerification.Submission.Audit

namespace ArithmeticAQFT.FastCoreChecks
open Shor ValidCoreChecks

-- Compare every constructor, sequence node, adjoint and operand of both computed trees.
deriving instance BEq for LowGate

#guard buildCoreFast mixed ctx cfg.env.modulus_gt_one cfg.coprime capacity == buildCore mixed ctx capacity

#guard step5Residue 1 2 == 0
#guard step5Residue 7 12 == 6
#guard step5Residue 23 15 == 14
-- For an odd N and multiplier 2, the inverse and the cleanup residue both equal (N + 1)/2.
#guard step5Residue 2 (2^127 - 1) == 2^126

end ArithmeticAQFT.FastCoreChecks

#assert_axioms _root_.ArithmeticAQFT.step5Residue_eq
#assert_axioms _root_.ArithmeticAQFT.corePlanFast_eq
#assert_axioms _root_.ArithmeticAQFT.buildCoreFast_eq
