import Models.RISCV64SHA256

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)

def seedWrapperDescriptor (s : CPU) := s.reg 10#5
def seedWrapperSource (s : CPU) := s.reg 10#5 + s.mem.read64 (s.reg 10#5 + 8#64)

end Crypto.SHA512Block.RISCV64
