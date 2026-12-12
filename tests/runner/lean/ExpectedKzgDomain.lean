import Proofs.KzgDomain

open Crypto.Baseline
open Crypto.KzgBitReversal (Index address)
open Crypto.Kzg.Domain.Qualified (upstream_size)
open Crypto.Kzg.FrInverse (decode)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Kzg (rootsOfUnityBrp)

namespace Crypto.Kzg.Domain.Qualified

namespace ARM64

example : Stateless.Equal kzg_domain.requirements := kzg_domain.equal

example {base} (s out : Arm64.State) (r : Result base s out) (i : Index 12) :
    out.readReg64 .x0 = 0 ∧
    ofLE (outputWord s out i) < modulus ∧
      decode (outputWord s out i) = (rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt) :=
  ⟨r.status, r.decoded i⟩

end ARM64

namespace X86_64

example : Stateless.Equal (kzg_domain.requirements .baseline) := kzg_domain.equal .baseline
example : Stateless.Equal (kzg_domain.requirements .sha) := kzg_domain.equal .sha

example {profile base} (s out : X86.Cpu) (r : Result profile base s out) (i : Index 12) :
    let word := Vector.ofFn fun j : Fin 32 => UInt8.ofBitVec (out.mem.read (address (s.regs.get .rdi) i j))
    out.regs.get .rax = 0 ∧ ofLE word < modulus ∧
      decode word = (rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt) :=
  ⟨r.status, r.decoded i⟩

end X86_64

namespace RISCV64

example : Stateless.Equal kzg_domain.requirements := kzg_domain.equal

example {base} (s out : Crypto.RISCV64.CPU) (r : Result base s out) (i : Index 12) :
    let word := Vector.ofFn fun j : Fin 32 => UInt8.ofBitVec (out.mem.read8 (address (s.reg 10#5) i j))
    out.reg 10#5 = 0 ∧ ofLE word < modulus ∧
      decode word = (rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt) :=
  ⟨r.status, r.decoded i⟩

end RISCV64
end Crypto.Kzg.Domain.Qualified
