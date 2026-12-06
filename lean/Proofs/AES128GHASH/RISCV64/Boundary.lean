import Proofs.AES128GHASH.RISCV64.Message
import Proofs.AES128GHASH.RISCV64.NativeMultiply
import Proofs.HMACSHA256.RISCV64Scheduling

namespace AES128GHASH.RV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

def stateRegion (s : CPU) : Region := ⟨s.reg 10#5, 16⟩
def keyRegion (s : CPU) : Region := ⟨s.reg 11#5, 16⟩
def sourceRegion (s : CPU) : Region := ⟨s.reg 12#5, (count s).toNat⟩
def frameRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 32
def imageRegion (base : Addr) : Region := ⟨base, byteLength imageBytes + 2⟩

def callScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (keyRegion s).Contains p ∨ (sourceRegion s).Contains p ∨ (imageRegion base).Contains p
  exclusive p := (stateRegion s).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  machine : Machine
  entry : cpu.pc = base
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : loaded base cpu
  executable : Crypto.Poly1305.RISCV64.CodeGrants imageBytes base cpu
  fetch : ChunkCodePlacement imageBytes base cpu.mem
  board : ScalarBoard machine
  agreement : StateAgrees machine cpu
  addresses : ∀ p, (callScope base cpu).protected p → RAMWindow p 1
  permissions : ScopedPermissions (callScope base cpu) cpu.mem
  stackAvailable : 32 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stateValid : (stateRegion cpu).Valid
  keyValid : (keyRegion cpu).Valid
  sourceValid : (sourceRegion cpu).Valid
  frameState : (frameRegion cpu).Disjoint (stateRegion cpu)
  ownership : ∀ p, (callScope base cpu).exclusive p → ¬ (callScope base cpu).shared p
  stackRead : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stateRead : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  keyRead : ∀ p, (keyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  sourceRead : ∀ p, (sourceRegion cpu).Contains p → cpu.mem.canRead p 1 = true

def Invocation.reference {base : Addr} (call : Invocation base) : Block :=
  ethUpdate (fullWords call.cpu.mem (stateRegion call.cpu).base).pack
    (fullWords call.cpu.mem (keyRegion call.cpu).base).pack
    (message call.cpu.mem (sourceRegion call.cpu).base (sourceRegion call.cpu).bytes)

/-- The linked call's geometry and instruction grants. The enclosing call supplies
the system state and borrow permissions when transferring the replay to Sail. -/
structure SerialInvocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : loaded base cpu
  executable : Crypto.Poly1305.RISCV64.CodeGrants imageBytes base cpu
  stackAvailable : 32 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stateValid : (stateRegion cpu).Valid
  keyValid : (keyRegion cpu).Valid
  sourceValid : (sourceRegion cpu).Valid
  frameState : (frameRegion cpu).Disjoint (stateRegion cpu)
  ownership : ∀ p, (callScope base cpu).exclusive p → ¬ (callScope base cpu).shared p
  stackRead : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stateRead : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  keyRead : ∀ p, (keyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  sourceRead : ∀ p, (sourceRegion cpu).Contains p → cpu.mem.canRead p 1 = true

def Invocation.serial {base : Addr} (call : Invocation base) : SerialInvocation base where
  cpu := call.cpu
  entry := call.entry
  link := call.link
  code := call.code
  executable := call.executable
  stackAvailable := call.stackAvailable
  stackAligned := call.stackAligned
  stateValid := call.stateValid
  keyValid := call.keyValid
  sourceValid := call.sourceValid
  frameState := call.frameState
  ownership := call.ownership
  stackRead := call.stackRead
  stackWrite := call.stackWrite
  stateRead := call.stateRead
  stateWrite := call.stateWrite
  keyRead := call.keyRead
  sourceRead := call.sourceRead

def SerialInvocation.reference {base : Addr} (call : SerialInvocation base) : Block :=
  ethUpdate (fullWords call.cpu.mem (stateRegion call.cpu).base).pack
    (fullWords call.cpu.mem (keyRegion call.cpu).base).pack
    (message call.cpu.mem (sourceRegion call.cpu).base (sourceRegion call.cpu).bytes)

def preservedReg (r : Reg) : Prop :=
  r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ 18 ≤ r.toNat ∧ r.toNat ≤ 27

structure Result {base : Addr} (call : Invocation base) (cpu : CPU) (native : Machine) : Prop where
  returned : cpu.pc = call.cpu.reg 1#5
  stack : cpu.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ r, preservedReg r → cpu.reg r = call.cpu.reg r
  hardware : StateAgrees native cpu
  platform : SystemRegistersAgree call.machine native
  output : (fullWords cpu.mem (stateRegion call.cpu).base).pack = call.reference
  frame : ∀ p, (callScope base call.cpu).protected p → ¬ (frameRegion call.cpu).Contains p →
    ¬ (stateRegion call.cpu).Contains p → cpu.mem.cells p = call.cpu.mem.cells p

end AES128GHASH.RV64
