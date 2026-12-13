import Proofs.Ed25519Verify.RISCV64DecodeCall

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute scalar dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode
  observePolyCode_length decodeNative NativeOp)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

private def mv (d s : Reg) := scalar (.add d 0 s) 2
private def addi (d s : Reg) (n : Addr) (bytes : Nat) := scalar (.addi d s n) bytes

inductive Stage | hash | reduce | baseMul | keyMul | negateX | negateT | add | encode

def Stage.index : Stage → Nat
  | .hash => 59
  | .reduce => 64
  | .baseMul => 67
  | .keyMul => 72
  | .negateX => 81
  | .negateT => 93
  | .add => 105
  | .encode => 109

def Stage.start : Stage → Nat
  | .hash => 208
  | .reduce => 222
  | .baseMul => 230
  | .keyMul => 248
  | .negateX => 276
  | .negateT => 302
  | .add => 328
  | .encode => 338

def Stage.site : Stage → Nat
  | .hash => 218
  | .reduce => 226
  | .baseMul => 244
  | .keyMul => 254
  | .negateX => 282
  | .negateT => 308
  | .add => 334
  | .encode => 342

def Stage.target : Stage → Nat
  | .hash => 0x280
  | .reduce => 0x300
  | .baseMul | .keyMul => 0x940
  | .negateX | .negateT => 0x15c0
  | .add => 0xac0
  | .encode => 0xdf0

def Stage.setup : Stage → List Op
  | .hash => [addi 10 2 480 2, addi 11 28 272 4, mv 12 9, addi 13 2 384 2]
  | .reduce => [addi 11 2 448 2, addi 10 2 384 2]
  | .baseMul => [addi 10 18 32 4, scalar (.auipc 11 4096) 4, addi 11 11 0x6c6 4, addi 12 2 128 2]
  | .keyMul => [addi 10 2 448 2, mv 11 2, addi 12 2 256 2]
  | .negateX => [addi 10 2 576 2, addi 11 2 256 2, mv 12 2]
  | .negateT => [addi 10 2 576 2, addi 11 2 352 2, mv 12 2]
  | .add => [addi 10 2 128 2, addi 11 2 256 2, addi 12 2 384 2]
  | .encode => [mv 11 2, addi 10 2 384 2]

def Stage.call (stage : Stage) : Op :=
  .core (.core (.jal 1 (BitVec.ofNat 64 stage.target - BitVec.ofNat 64 stage.site)))

def Stage.code (stage : Stage) := stage.setup ++ [stage.call]
def Stage.enter (stage : Stage) (s : CPU) := execute stage.code s

def Stage.args (stage : Stage) (s : CPU) : Addr × Addr × Addr :=
  match stage with
  | .hash => (s.reg 2 + 480#64, s.reg 28 + 272#64, s.reg 9)
  | .reduce => (s.reg 2 + 384#64, s.reg 2 + 448#64, s.reg 12)
  | .baseMul => (s.reg 18 + 32#64, s.pc + 0x16ca#64, s.reg 2 + 128#64)
  | .keyMul => (s.reg 2 + 448#64, s.reg 2, s.reg 2 + 256#64)
  | .negateX => (s.reg 2 + 576#64, s.reg 2 + 256#64, s.reg 2)
  | .negateT => (s.reg 2 + 576#64, s.reg 2 + 352#64, s.reg 2)
  | .add => (s.reg 2 + 128#64, s.reg 2 + 256#64, s.reg 2 + 384#64)
  | .encode => (s.reg 2 + 384#64, s.reg 2, s.reg 12)

structure EnteredStage (stage : Stage) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 stage.target
  link : t.reg 1 = base + BitVec.ofNat 64 (stage.site + 4)
  stack : t.reg 2 = s.reg 2
  arguments : (t.reg 10, t.reg 11, t.reg 12) = stage.args s
  hashOutput : stage = .hash → t.reg 13 = s.reg 2 + 384#64
  memory : t.mem = s.mem

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem stage_effect (stage : Stage) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 stage.start) :
    EnteredStage stage base s (stage.enter s) := by
  cases stage <;> constructor <;>
    simp (config := {decide := true}) [Stage.enter, Stage.code, Stage.setup, Stage.call,
      Stage.site, Stage.target, Stage.start, Stage.args, addi, mv, execute, scalar,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.advance, CPU.put, pc, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem stage_replay {scope : BorrowScope} {base : Addr} {s : CPU} (stage : Stage)
    (text : CallerText image base extent s)
    (pc : s.pc = base + BitVec.ofNat 64 stage.start) (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode stage.code s) (stage.enter s) := by
  have noData : dataEvents stage.code s = [] := by cases stage <;> rfl
  apply segment (start := stage.index) (count := stage.setup.length + 1) _ text
  · have offset : byteLength (leading stage.index) = stage.start := by cases stage <;> decide +kernel
    rwa [offset]
  · exact even
  · cases stage <;> decide +kernel
  · cases stage <;> unfold ChunkPacked <;> decide +kernel
  · cases stage <;> decide +kernel
  · cases stage <;> decide +kernel
  · cases stage <;> decide +kernel
  · exact permissions
  · intro e appears
    rw [noData] at appears
    contradiction

set_option maxHeartbeats 2000000 in
theorem stage_public (stage : Stage) {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode stage.code s = observePolyCode stage.code t := by
  cases stage <;>
    simp (config := {decide := true}) [Stage.code, Stage.setup, Stage.call, Stage.site, Stage.target,
      addi, mv, scalar, observePolyCode, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Op.accesses, CPU.advance,
      CPU.put, pc, Op.width, Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.width]

end Crypto.Ed25519.Verify.RISCV64
