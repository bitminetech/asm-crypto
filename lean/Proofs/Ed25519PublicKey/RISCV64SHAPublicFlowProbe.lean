import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.SHA512Block.RISCV64BlockCoreSail

namespace Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (publicPath)
private def parse := publicPath (inputBlockOps 16) [0, 2, 10, 11, 25, 28]
private def setup := publicPath [scheduleStartCode] (parse.getD [])
private def schedule := publicPath (scheduleIterations 64) (setup.getD [])
private def entry := publicPath roundEntryCode (schedule.getD [])
private def loop := publicPath (iterateGroups 10) (entry.getD [] ++ [24])
private def ended := publicPath (feedWords 8) (loop.getD [])
#eval parse
#eval setup
#eval schedule
#eval entry
#eval loop
#eval ended
end Crypto.SHA512Block.RISCV64
