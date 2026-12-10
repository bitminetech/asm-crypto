import Proofs.BlsG1NegCanonicalEqual

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.ARM64Actual.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.ARM64Actual.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg.equal

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg.requirements :=
  Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg.equal

namespace Crypto.BlsG1Neg.ARM64Actual
open Arm64 Crypto.BlsG1Neg.ARM64
example {base : Word} (c : Invocation base) :
    let input := pointAt c.cpu.mem (c.cpu.readReg64 .x0)
    let output := pointAt (complete c.cpu).mem (c.cpu.readReg64 .x1)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := c.serialEthLib
end Crypto.BlsG1Neg.ARM64Actual

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.RISCV64 Crypto.BlsG1Neg.ARM64
example {base : Addr} (c : Invocation base) :
    let input := pointAt c.cpu.mem (source c.cpu)
    let output := pointAt (complete c.cpu).mem (destination c.cpu)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := c.serialEthLib
end Crypto.BlsG1Neg.RISCV64Actual

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.X86_64
example {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    let input := Crypto.BlsG1Neg.ARM64.pointAt (byteView c.cpu.mem) (xSource c.cpu)
    let output := Crypto.BlsG1Neg.ARM64.pointAt (byteView (complete accelerated c.cpu).mem) (xDestination c.cpu)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := c.serialEthLib
end Crypto.BlsG1Neg.X86Profiles

