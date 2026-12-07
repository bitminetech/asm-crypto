import Proofs.SHA512Blocks.RISCV64OrdinaryOneShotEqual

namespace Crypto.SHA512OneShot.RISCV64.sha512

abbrev requirements := Crypto.SHA512Blocks.RISCV64.Caller.sha512.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.SHA512Blocks.RISCV64.Caller.sha512.equal

end Crypto.SHA512OneShot.RISCV64.sha512
