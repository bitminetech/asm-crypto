import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.AES128CTR.RISCV64SboxLeafReplay
import Proofs.AES128CTR.RISCV64SboxABI
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.SboxReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions aligned_link)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def sboxStackRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 320
def sboxDataRegion (s : CPU) : Region := planeRegion (s.reg 10#5)

def sboxScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := codeBytes base p
  exclusive p := (sboxStackRegion s).Contains p ∨ (sboxDataRegion s).Contains p

structure SboxInvocation (base : BitVec 64) where
  cpu : CPU
  stackAvailable : 320 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  dataValid : (sboxDataRegion cpu).Valid
  dataAligned : (cpu.reg 10#5).toNat % 8 = 0
  apart : (sboxStackRegion cpu).Disjoint (sboxDataRegion cpu)
  stackRead : ∀ p, (sboxStackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (sboxStackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (sboxDataRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  dataWrite : ∀ p, (sboxDataRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  pc : cpu.pc = CtrRoutine.sbox.address base
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  permissions : ScopedPermissions (sboxScope base cpu) cpu.mem
  platform : CtrBoard base cpu (sboxScope base cpu)

def SboxInvocation.Environment {base : BitVec 64} (call : SboxInvocation base) :=
  CtrEnvironment (sboxScope base call.cpu)

structure SboxCallResult {base : BitVec 64} (call : SboxInvocation base) (out : CPU) : Prop where
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 8, out.reg (inputReg i) = call.cpu.reg (inputReg i)
  untouched : ∀ r ∈ sboxUntouched, out.reg r = call.cpu.reg r
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  output : sboxLanes (fun i => out.mem.read64 (laneAddress call.cpu i)) =
    Crypto.Reference.aes128Sbox (sboxLanes (sourcePlanes call.cpu))
  frame : ∀ p, (sboxScope base call.cpu).protected p → ¬(sboxStackRegion call.cpu).Contains p →
    ¬(sboxDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem sbox_permissions {base : BitVec 64} (call : SboxInvocation base) : SboxPermissions call.cpu := by
  let s := call.cpu
  have stackValid := stackRegion_valid _ _ call.stackAvailable
  have stackAligned : (sboxStackRegion s).base.toNat % 8 = 0 := by
    have h := stackRegion_aligned _ 320 call.stackAligned (by decide) call.stackAvailable
    change (sboxStackRegion s).base.toNat % 16 = 0 at h
    omega
  constructor
  · intro i
    exact word_region_read s _ stackValid call.stackRead _ (by change _ ≤ 320; have := i.isLt; omega)
      stackAligned (by omega)
  · intro i
    exact word_region_write s _ stackValid call.stackWrite _ (by change _ ≤ 320; have := i.isLt; omega)
      stackAligned (by omega)
  · intro i
    exact word_region_read s _ call.dataValid call.dataRead _ (by change _ ≤ 64; have := i.isLt; omega)
      call.dataAligned (by omega)
  · intro i
    exact word_region_write s _ call.dataValid call.dataWrite _ (by change _ ≤ 64; have := i.isLt; omega)
      call.dataAligned (by omega)

attribute [local irreducible] executeSbox sboxEvents

set_option maxRecDepth 8192 in
theorem sbox_scheduled {base : BitVec 64} (call : SboxInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (sboxEvents call.cpu) out ∧
      call.platform.SystemExecution env (sboxEvents call.cpu) out ∧
      (sboxEvents call.cpu).length ≤ 71 + 242 * sboxOperations.length ∧ SboxCallResult call out ∧
      ∀ e ∈ sboxEvents call.cpu, ∀ a ∈ e, CallAccess (sboxScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have apart := sbox_separation_of_regions s call.stackAvailable call.dataValid call.apart
  obtain ⟨native, bound⟩ := sbox_leaf_native_observed base s call.pc (sbox_permissions call) call.code call.executable
  obtain ⟨value, ptr, ret, stack, saved, _⟩ := sbox_leaf_effect s apart
  have untouched (r : Reg) (member : r ∈ sboxUntouched) := sbox_keeps_untouched s r member
  have platform (r : Reg) (member : r = 3#5 ∨ r = 4#5) := native.keeps_platform_register call.code r member
  have frame (p : BitVec 64) (off : ¬(sboxStackRegion s).Contains p) (data : ¬(sboxDataRegion s).Contains p) :=
    sbox_leaf_frame s apart p (caller_outside_delta _ (stackRegion_valid _ _ call.stackAvailable) p off)
      (caller_outside_delta _ call.dataValid p data)
  generalize executeSbox s = serial at native value ptr ret stack saved untouched platform frame
  obtain ⟨out, path, same, allowed⟩ := native.scheduled_borrowed call.permissions env (fun _ h => .inl h)
  have observed (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, path, call.platform.execute_preserves_system call.code path (fun _ h => .inl h) allowed, bound,
    ⟨same.pc.symm.trans (ret.trans (aligned_link _ call.link)), (observed _).trans stack,
      fun i => (observed _).trans (saved i),
      fun r member => (observed _).trans (untouched r member),
      fun r reg => (observed _).trans (platform r reg), ?_, ?_⟩, allowed⟩
  · have sameWords : (fun i => out.mem.read64 (laneAddress s i)) = sourcePlanes serial := by
      funext i
      change out.mem.read64 (laneAddress s i) = serial.mem.read64 (laneAddress serial i)
      have address : laneAddress serial i = laneAddress s i :=
        congrArg (fun p : BitVec 64 => p + BitVec.ofNat 64 (8 * i.val)) ptr
      rw [address]
      exact read64_eq_of_cells (m := out.mem) (n := serial.mem) (laneAddress s i) (fun j =>
        (same.memory _ (.inr (.inr (plane_region_byte _ call.dataValid i j)))).symm)
    change sboxLanes (fun i => out.mem.read64 (laneAddress s i)) =
      Crypto.Reference.aes128Sbox (sboxLanes (sourcePlanes s))
    rw [sameWords, value, sbox_lanes_substitute]
  · intro p owned off data
    exact (same.memory p owned).symm.trans (frame p off data)

def sboxSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := SboxInvocation
  Environment := SboxInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => sboxScope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := SboxCallResult
  stepBound _ := 71 + 242 * sboxOperations.length
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.SystemExecution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.SystemExecution env events out
  samePublic a b := PublicFlow sboxPublicRegisters a.cpu b.cpu

namespace aes128_sbox

def requirements : Stateless.Requirements := sboxSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine sboxSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, sail, bound, result, rights⟩ := sbox_scheduled call env
    refine ⟨out, _, ⟨ran, sail⟩, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, sailA, _, _, _⟩ := sbox_scheduled a envA
    obtain ⟨outB, runB, sailB, _, _, _⟩ := sbox_scheduled b envB
    have equalTrace := sbox_leaf_public_trace same
    rw [← equalTrace] at runB sailB
    exact ⟨outA, outB, _, _, ⟨runA.costed profile, sailA⟩, ⟨runB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end aes128_sbox
end Crypto.AES128CTR.RISCV64
