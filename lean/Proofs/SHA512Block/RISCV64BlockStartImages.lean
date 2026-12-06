import Proofs.SHA512Block.RISCV64BlockCore

namespace Crypto.SHA512Block.RISCV64

def scheduleStartImage := (Crypto.SHA512SeedImage.RISCV64.blocks.drop 29).take 1
def roundEntryImage := (Crypto.SHA512SeedImage.RISCV64.blocks.drop 59).take 12

end Crypto.SHA512Block.RISCV64
