import ConclusionBridge
import CertifiedPathOracle

namespace A181199.Proof
open A181199.Conclusion A181199.ClassRatOps A181199.CertifiedPathOracle

theorem actual_matches (n : ℕ) (hn : 7≤n) :
    Matches n ((n:ℝ)-7) (baseThree n) (baseFive n) :=
  matches_of_oracle n hn (oracle_vertices n hn _ _)

end A181199.Proof
