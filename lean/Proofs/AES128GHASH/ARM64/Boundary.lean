import Proofs.AES128GHASH.ARM64.Encoding
import Reference.AES128GHASH
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedScheduledGuarantees

namespace AES128GHASH.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction)

def yRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 16⟩
def hRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 16⟩
def inputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, (count s).toNat⟩
def scratchRegion (s : Arm64.State) : Region := ⟨s.sp - 16#64, 16⟩
def codeRegion (base : BitVec 64) : Region := ⟨base, 212⟩

def ghashScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (hRegion s).Contains p ∨ (inputRegion s).Contains p ∨ (codeRegion base).Contains p
  exclusive p := (yRegion s).Contains p ∨ (scratchRegion s).Contains p

structure SerialInvocation (base : BitVec 64) where
  cpu : Arm64.State
  entry : cpu.pc = base
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  stackAvailable : 16 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stateAligned : (yRegion cpu).base.toNat % 8 = 0
  keyAligned : (hRegion cpu).base.toNat % 8 = 0
  stateExtent : (yRegion cpu).Valid
  keyExtent : (hRegion cpu).Valid
  inputExtent : (inputRegion cpu).Valid
  stackExtent : (scratchRegion cpu).Valid
  stateStack : (yRegion cpu).Disjoint (scratchRegion cpu)
  stackInput : (scratchRegion cpu).Disjoint (inputRegion cpu)
  stateRead : ∀ p, (yRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (yRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  keyRead : ∀ p, (hRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true

structure Invocation (base : BitVec 64) where
  cpu : Arm64.State
  entry : cpu.pc = base
  live : cpu.status = .Running
  code : (image base).CodeLoaded cpu.mem
  stackAvailable : 16 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stateAligned : (yRegion cpu).base.toNat % 8 = 0
  keyAligned : (hRegion cpu).base.toNat % 8 = 0
  stateExtent : (yRegion cpu).Valid
  keyExtent : (hRegion cpu).Valid
  inputExtent : (inputRegion cpu).Valid
  stackExtent : (scratchRegion cpu).Valid
  codeExtent : (codeRegion base).Valid
  stateStack : (yRegion cpu).Disjoint (scratchRegion cpu)
  separate : ∀ p, (ghashScope base cpu).exclusive p → ¬(ghashScope base cpu).shared p
  stateRead : ∀ p, (yRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (yRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  keyRead : ∀ p, (hRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (ghashScope base cpu) cpu.mem

def Invocation.toSerialInvocation {base : BitVec 64} (call : Invocation base) : SerialInvocation base where
  cpu := call.cpu
  entry := call.entry
  live := call.live
  code := call.code
  stackAvailable := call.stackAvailable
  stackAligned := call.stackAligned
  linkAligned := call.linkAligned
  stateAligned := call.stateAligned
  keyAligned := call.keyAligned
  stateExtent := call.stateExtent
  keyExtent := call.keyExtent
  inputExtent := call.inputExtent
  stackExtent := call.stackExtent
  stateStack := call.stateStack
  stackInput p inside := call.separate p (.inr inside.1) (.inr (.inl inside.2))
  stateRead := call.stateRead
  stateWrite := call.stateWrite
  keyRead := call.keyRead
  inputRead := call.inputRead
  stackRead := call.stackRead
  stackWrite := call.stackWrite

def Invocation.Environment {base : BitVec 64} (call : Invocation base) :=
  BorrowEnvironment (ghashScope base call.cpu) (fun _ => True)

def SerialInvocation.message {base : BitVec 64} (call : SerialInvocation base) : ByteArray :=
  ⟨((List.range (inputRegion call.cpu).bytes).map
    (bytesAt call.cpu.mem (inputRegion call.cpu).base)).toArray⟩

def SerialInvocation.reference {base : BitVec 64} (call : SerialInvocation base) : Block :=
  ethUpdate (limbsAt call.cpu.mem (yRegion call.cpu).base).pack
    (limbsAt call.cpu.mem (hRegion call.cpu).base).pack call.message

def Invocation.message {base : BitVec 64} (call : Invocation base) := call.toSerialInvocation.message

def Invocation.reference {base : BitVec 64} (call : Invocation base) := call.toSerialInvocation.reference

def budget (n : Nat) : Nat := 14 + 1888 * ((n + 15) / 16)

structure SerialResult {base : BitVec 64} (call : SerialInvocation base) (out : Arm64.State) : Prop where
  output : (limbsAt out.mem (yRegion call.cpu).base).pack = call.reference
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, ¬(yRegion call.cpu).Contains p → ¬(scratchRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

structure Result {base : BitVec 64} (call : Invocation base) (out : Arm64.State) : Prop where
  output : (limbsAt out.mem (yRegion call.cpu).base).pack = call.reference
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (ghashScope base call.cpu).protected p →
    ¬(yRegion call.cpu).Contains p → ¬(scratchRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

theorem scheduled_of_serial {base : BitVec 64} (call : Invocation base) (env : call.Environment)
    {code : List Arm64.Instr} {obs : List InstructionObservation} {serial : Arm64.State}
    (replay : Replay (image base) call.cpu code obs serial)
    (localCode : code.all localInstruction = true) (proved : Result call serial) :
    ∃ out, ScheduledExecution (image base) env 0 call.cpu obs out ∧ Result call out ∧
      ∀ e ∈ obs, CallAccess (ghashScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨out, actual, cpu, mem⟩ := replay.scheduled localCode env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  have result : (limbsAt out.mem (yRegion call.cpu).base).pack =
      (limbsAt serial.mem (yRegion call.cpu).base).pack := by
    apply limbsAt_congr
    intro i inside
    have owns := caller_region_contains_offset _ call.stateExtent i (by exact inside)
    exact read8_of_cell _ (mem _ (.inr (.inl owns))).symm
  exact ⟨out, actual, ⟨result.trans proved.output, (congrArg Arm64.State.pc cpu).symm.trans proved.returns,
    (congrArg Arm64.State.status cpu).symm.trans proved.running, modeled_abi_of_projection _ _ _ _ rfl cpu proved.abi,
    fun p owns y scratch => (mem p owns).symm.trans (proved.frame p owns y scratch)⟩,
    replay.borrowed_accesses localCode call.permissions⟩

#print axioms scheduled_of_serial
end AES128GHASH.ARM64
