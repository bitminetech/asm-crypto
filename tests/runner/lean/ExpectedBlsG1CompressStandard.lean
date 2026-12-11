import Proofs.BlsG1CompressEqual

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open Crypto.BlsG1Compress
open Crypto.BlsG1Neg (Point)
open Crypto.BlsFp6Mul (toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

example (p : Point) :
    reference p = G1.compress (⟨toFp (ofLE p.x), toFp (ofLE p.y), toFp (ofLE p.z)⟩ : G1 Fp) := rfl

example (p : G1 Fp) : encode p = G1.compress p := encode_agrees p

example (p : Point) (zero : ofLE p.z = 0) : reference p = G1.infinityBytes := by
  change G1.compress (Crypto.BlsG1Affine.decode p) = _
  have infinity : (Crypto.BlsG1Affine.decode p).isInfinity = true := by
    change (toFp (ofLE p.z)).isZero = true
    rw [zero]
    decide +kernel
  unfold G1.compress
  rw [if_pos infinity]
  rfl

example : Crypto.Baseline.Stateless.Equal ARM64.bls_g1_compress.requirements :=
  ARM64.bls_g1_compress.equal
example : Crypto.Baseline.Stateless.Equal X86_64.bls_g1_compress.requirements :=
  X86_64.bls_g1_compress.equal
example : Crypto.Baseline.Stateless.Equal X86_64.ADX.bls_g1_compress.requirements :=
  X86_64.ADX.bls_g1_compress.equal
example : Crypto.Baseline.Stateless.Equal RISCV64.bls_g1_compress.requirements :=
  RISCV64.bls_g1_compress.equal

namespace Crypto.BlsG1Compress.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)

example {base} (c : Caller base) :
    (input c.cpu).bytes = 144 ∧ (output c.cpu).bytes = 48 ∧ (frame c.cpu).bytes = 1488 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env trace out) :
    LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧
      ∃ serial, LinkedExecution (imageAt base) c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end Crypto.BlsG1Compress.ARM64

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.RISCV64 (CPU Access)

example {base} (c : Caller base) :
    (input c.cpu).bytes = 144 ∧ (output c.cpu).bytes = 48 ∧ (frame c.cpu).bytes = 1600 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List (List Access)) (out : CPU) (run : specification.scheduled c env trace out) :
    AmbientSailExecution env trace out ∧
      ∃ serial, FullPath base c.cpu c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end Crypto.BlsG1Compress.RISCV64

namespace Crypto.BlsG1Compress.X86_64

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)

example {base} (c : Caller base) :
    (input c.cpu).bytes = 144 ∧ (output c.cpu).bytes = 48 ∧ (frame c.cpu).bytes + (incoming c.cpu).bytes = 1392 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List Event) (out : X86.Cpu) (run : specification.scheduled c env trace out) :
    LinkedSchedule (linked base (affineEntry c.cpu)) (callAuthority c) env 0 c.cpu trace out ∧
      ∃ serial, LinkedReplay (linked base (affineEntry c.cpu)) (callAuthority c) c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

end Crypto.BlsG1Compress.X86_64

namespace Crypto.BlsG1Compress.X86_64.ADX

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)

example {base} (c : Caller base) :
    (input c.cpu).bytes = 144 ∧ (output c.cpu).bytes = 48 ∧ (frame c.cpu).bytes + (incoming c.cpu).bytes = 1392 :=
  ⟨rfl, rfl, rfl⟩

example {base} (c : Caller base) (env : c.Environment)
    (trace : List Event) (out : X86.Cpu) (run : specification.scheduled c env trace out) :
    LinkedSchedule (linked base (affineEntry c.cpu)) (callAuthority c) env 0 c.cpu trace out ∧
      ∃ serial, LinkedReplay (linked base (affineEntry c.cpu)) (callAuthority c) c.cpu trace serial ∧
        ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p := run

end Crypto.BlsG1Compress.X86_64.ADX
