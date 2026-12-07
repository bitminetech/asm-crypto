import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64BlockCore

namespace Crypto.SHA512Block.RISCV64

def scheduleStartImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 30).take 1
def roundEntryImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 60).take 12

end Crypto.SHA512Block.RISCV64
