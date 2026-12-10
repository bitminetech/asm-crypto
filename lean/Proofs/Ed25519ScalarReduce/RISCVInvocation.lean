import Proofs.Ed25519ScalarReduce.RISCVCalls
import Proofs.Ed25519ScalarReduce.Modulus
import Proofs.Ed25519ScalarMul.RISCV64Invocation
import Proofs.ModularAdd.RISCVEqual
import Proofs.Ed25519ScalarAdd.RISCVEqual

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (loaded)

def inputRegion (s : CPU) : Region := ⟨s.reg 10, 64⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11, 32⟩
def stackRegion (s : CPU) : Region := Crypto.HMACSHA256.stackRegion (s.reg 2) 272
def localRegion (s : CPU) : Region := regionSlice (stackRegion s) 32 128
def poolRegion (base : Addr) : Region := ⟨base + modulusDelta, 136⟩

inductive Text where
  | entry | multiply | addition

def Text.bytes : Text → List (Array UInt8)
  | .entry => image
  | .multiply => ScalarMulImage.RISCV64.instructions
  | .addition => Crypto.Ed25519.ScalarAdd.RISCV64.instructions

def Text.address (base : Addr) : Text → Addr
  | .entry => base
  | .multiply => base + mulDelta
  | .addition => base + addDelta

def Text.region (base : Addr) (text : Text) : Region := ⟨text.address base, byteLength text.bytes + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ text : Text, (text.region base).Contains p) ∨ (poolRegion base).Contains p ∨
    ((inputRegion s).Contains p ∧ ¬ (outputRegion s).Contains p)
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  code : ∀ text : Text, loaded text.bytes (text.address base) cpu
  codeValid : ∀ text : Text, (text.region base).Valid
  executable : ∀ text : Text, cpu.mem.canExec (text.address base) (text.region base).bytes = true
  codeAlign : base.toNat % 2 = 0
  pool : Readable (poolRegion base) cpu.mem
  poolWords : ∀ i : Fin 17,
    cpu.mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]!
  input : Readable (inputRegion cpu) cpu.mem
  stack : Readable (stackRegion cpu) cpu.mem
  outputValid : (outputRegion cpu).Valid
  inputOutput : (inputRegion cpu).Disjoint (outputRegion cpu)
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackPool : (stackRegion cpu).Disjoint (poolRegion base)
  outputPool : (outputRegion cpu).Disjoint (poolRegion base)
  stackCode : ∀ text : Text, (stackRegion cpu).Disjoint (text.region base)
  outputCode : ∀ text : Text, (outputRegion cpu).Disjoint (text.region base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  alignedStack : (cpu.reg 2).toNat % 16 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0

theorem local_base (s : CPU) : (localRegion s).base = s.reg 2 - 240#64 := by
  change s.reg 2 - 272#64 + 32#64 = s.reg 2 - 240#64
  bv_omega

theorem Invocation.locals_valid {base : Addr} (call : Invocation base) : (localRegion call.cpu).Valid :=
  regionSlice_valid _ 32 128 call.stack.valid (by change 160 ≤ 272; decide)

theorem Invocation.locals_inside {base : Addr} (call : Invocation base) (p : Addr)
    (here : (localRegion call.cpu).Contains p) : (stackRegion call.cpu).Contains p :=
  regionSlice_inside _ 32 128 call.stack.valid (by change 160 ≤ 272; decide) p here

end Crypto.Ed25519.ScalarReduce.RISCV64
