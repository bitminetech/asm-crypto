import Proofs.SHA512Blocks.X86OrdinaryOneShotEqual

namespace Crypto.SHA512OneShot.X86_64.sha512

abbrev requirements := Crypto.SHA512Blocks.X86_64.Caller.sha512.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.SHA512Blocks.X86_64.Caller.sha512.equal

end Crypto.SHA512OneShot.X86_64.sha512
