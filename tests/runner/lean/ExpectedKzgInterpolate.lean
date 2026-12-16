import Proofs.KzgInterpolateEqual
import Proofs.KzgInterpolate.ARMFPCR

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Crypto.Kzg.Interpolate
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.BatchInverse (words residue)
open Crypto.Kzg.RootsOfUnity (Prefix)
open EthLib.Cryptography.Kzg (interpolateCosetEvals)

example (v : List Nat) (h : Nat) :
    reference v h = (interpolateCosetEvals (decodeValue h) (v.map decodeValue).toArray).map
      (fun p => p.toList.map encodeValue) := rfl

namespace Crypto.Kzg.Interpolate.ARM64

example : Crypto.Baseline.Stateless.Equal (kzg_interpolate.requirements) := kzg_interpolate.equal
example : limit = 876810 := by decide +kernel

example (s : Arm64.State) : (frame s).bytes = 464 := rfl

example {base} (s out : Arm64.State) (r : Returned base s out) :
    out.readReg64 .x0 = 0 ∧
    reference (words (poly s) s.mem 0 64) (residue s.mem (shiftInput s).base) =
      .ok (words (poly s) out.mem 0 64) ∧
    Crypto.Kzg.Fft.Canonical (poly s) out.mem 64 ∧
    residue out.mem (inverseSlot s).base = encodeValue (decodeValue (residue s.mem (shiftInput s).base)).inverse ∧
    Prefix out.mem (table s).base 64 64 ∧
    out.pc = s.readReg64 .lr :=
  ⟨r.status, r.value.matchSpec, r.value.canonical, r.value.factor, r.value.roots, r.returns⟩

end Crypto.Kzg.Interpolate.ARM64

namespace Crypto.Kzg.Interpolate.X86_64

example : Crypto.Baseline.Stateless.Equal (kzg_interpolate.requirements .baseline) := kzg_interpolate.equal .baseline
example : limit (stepBound .baseline) = 1148107 := by decide +kernel
example : Crypto.Baseline.Stateless.Equal (kzg_interpolate.requirements .sha) := kzg_interpolate.equal .sha
example : limit (stepBound .sha) = 1148107 := by decide +kernel

example (s : X86.Cpu) : (frame s).bytes + 8 = 400 := rfl

example {profile base} (s out : X86.Cpu) (r : Returned profile base s out) :
    out.regs.get .rax = 0 ∧
    reference (words (poly s) (Crypto.X86_64.byteView s.mem) 0 64) (residue (Crypto.X86_64.byteView s.mem) (shiftInput s).base) =
      .ok (words (poly s) (Crypto.X86_64.byteView out.mem) 0 64) ∧
    Crypto.Kzg.Fft.Canonical (poly s) (Crypto.X86_64.byteView out.mem) 64 ∧
    residue (Crypto.X86_64.byteView out.mem) (inverseSlot s).base = encodeValue (decodeValue (residue (Crypto.X86_64.byteView s.mem) (shiftInput s).base)).inverse ∧
    Prefix (Crypto.X86_64.byteView out.mem) (table s).base 64 64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 :=
  ⟨r.status, r.value.matchSpec, r.value.canonical, r.value.factor, r.value.roots, r.link, r.stack⟩

end Crypto.Kzg.Interpolate.X86_64

namespace Crypto.Kzg.Interpolate.RISCV64

example : Crypto.Baseline.Stateless.Equal (kzg_interpolate.requirements) := kzg_interpolate.equal
example : limit stepBound = 1647960 := by decide +kernel

example (s : Crypto.RISCV64.CPU) : (frame s).bytes = 592 := rfl

example {base} (s out : Crypto.RISCV64.CPU) (r : Returned base s out) :
    out.reg 10#5 = 0 ∧
    reference (words (poly s) s.mem 0 64) (residue s.mem (shiftInput s).base) =
      .ok (words (poly s) out.mem 0 64) ∧
    Crypto.Kzg.Fft.Canonical (poly s) out.mem 64 ∧
    residue out.mem (inverseSlot s).base = encodeValue (decodeValue (residue s.mem (shiftInput s).base)).inverse ∧
    Prefix out.mem (table s).base 64 64 ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  ⟨r.status, r.value.matchSpec, r.value.canonical, r.value.factor, r.value.roots, r.link, r.stack⟩

example {base} (c : FullCall base) (env : FullEnvironment base c.cpu) (es : List (List Crypto.RISCV64.Access))
    (out : Crypto.RISCV64.CPU) (h : specification.scheduled c env es out) :
    Execution c env es out := h

end Crypto.Kzg.Interpolate.RISCV64
