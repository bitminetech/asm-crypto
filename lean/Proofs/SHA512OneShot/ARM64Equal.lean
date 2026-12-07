import Proofs.SHA512Blocks.ARM64OneShotEqual

namespace Crypto.SHA512OneShot.ARM64.sha512

abbrev requirements := Crypto.SHA512Blocks.ARM64.Caller.sha512.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.SHA512Blocks.ARM64.Caller.sha512.equal

end Crypto.SHA512OneShot.ARM64.sha512
