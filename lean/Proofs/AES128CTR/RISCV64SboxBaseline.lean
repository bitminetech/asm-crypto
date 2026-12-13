import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.AES128CTR.RISCV64SboxLeafReplay
import Proofs.AES128CTR.RISCV64SboxABI
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.SboxReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (within_scope aligned_link)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_exec restricted_read8)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength)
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
  platform : CtrBoard base cpu (sboxScope base cpu)

def SboxInvocation.Environment {base : BitVec 64} (call : SboxInvocation base) :=
  CtrEnvironment (sboxScope base call.cpu)

structure SboxCallResult {base : BitVec 64} (call : SboxInvocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 8, out.reg (inputReg i) = call.cpu.reg (inputReg i)
  untouched : ∀ r ∈ sboxUntouched, out.reg r = call.cpu.reg r
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  output : sboxLanes (fun i => out.mem.read64 (laneAddress call.cpu i)) =
    Crypto.Reference.aes128Sbox (sboxLanes (sourcePlanes call.cpu))
  frame : ∀ p, (sboxScope base call.cpu).protected p → ¬(sboxStackRegion call.cpu).Contains p →
    ¬(sboxDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem sbox_permissions {base : BitVec 64} (call : SboxInvocation base) (s : CPU)
    (regs : s.regs = call.cpu.regs)
    (stackRead : ∀ p, (sboxStackRegion s).Contains p → s.mem.canRead p 1 = true)
    (stackWrite : ∀ p, (sboxStackRegion s).Contains p → s.mem.canWrite p 1 = true)
    (dataRead : ∀ p, (sboxDataRegion s).Contains p → s.mem.canRead p 1 = true)
    (dataWrite : ∀ p, (sboxDataRegion s).Contains p → s.mem.canWrite p 1 = true) : SboxPermissions s := by
  have reg (r : Reg) : s.reg r = call.cpu.reg r := by unfold CPU.reg; rw [regs]
  have available : 320 ≤ (s.reg 2#5).toNat := by rw [reg]; exact call.stackAvailable
  have aligned : (s.reg 2#5).toNat % 16 = 0 := by rw [reg]; exact call.stackAligned
  have valid : (sboxDataRegion s).Valid := by
    simpa [sboxDataRegion, reg] using call.dataValid
  have dataAlign : (s.reg 10#5).toNat % 8 = 0 := by rw [reg]; exact call.dataAligned
  have stackValid := stackRegion_valid _ _ available
  have stackAligned : (sboxStackRegion s).base.toNat % 8 = 0 := by
    have h := stackRegion_aligned _ 320 aligned (by decide) available
    change (sboxStackRegion s).base.toNat % 16 = 0 at h
    omega
  constructor
  · intro i
    exact word_region_read s _ stackValid stackRead _ (by change _ ≤ 320; have := i.isLt; omega)
      stackAligned (by omega)
  · intro i
    exact word_region_write s _ stackValid stackWrite _ (by change _ ≤ 320; have := i.isLt; omega)
      stackAligned (by omega)
  · intro i
    exact word_region_read s _ valid dataRead _ (by change _ ≤ 64; have := i.isLt; omega)
      dataAlign (by omega)
  · intro i
    exact word_region_write s _ valid dataWrite _ (by change _ ≤ 64; have := i.isLt; omega)
      dataAlign (by omega)

private theorem sbox_owned {base : BitVec 64} (call : SboxInvocation base) :
    ∀ e ∈ sboxEvents call.cpu, ∀ a ∈ e, CallAccess (sboxScope base call.cpu) (memoryEvent a) := by
  let scope := sboxScope base call.cpu
  let v := call.cpu.write (restrictMem scope call.cpu.mem)
  have permissions : SboxPermissions v := sbox_permissions call v rfl
    (fun p h => restrict_byte_read (.inr (.inl h)) (call.stackRead p h))
    (fun p h => restrict_byte_write (.inl h) (call.stackWrite p h))
    (fun p h => restrict_byte_read (.inr (.inr h)) (call.dataRead p h))
    (fun p h => restrict_byte_write (.inr h) (call.dataWrite p h))
  have executable : CodeExecutable base v := by
    intro r
    refine ⟨(call.executable r).align, ?_⟩
    change (restrictMem scope call.cpu.mem).canExec (r.address base) (byteLength r.bytes) = true
    have held (i : Nat) (hi : i < byteLength r.bytes) :
        scope.protected (r.address base + BitVec.ofNat 64 i) := .inl ⟨r, i, by omega, rfl⟩
    rw [restricted_exec held]
    exact (call.executable r).executable
  have loaded : CtrCodeLoaded base v.mem := by
    refine ⟨?_, ?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 scope call.cpu.mem _)).trans (call.code.bytes r i hi)
    · intro r i hi
      have ex := Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _ |>.mp (executable r).executable i hi
      change (v.mem.perm _).x = true at ex
      simp [ex]
  have run := (sbox_leaf_native_observed base v call.pc permissions loaded executable).1
  have rights := run.borrowed_accesses (restricted_scope scope call.cpu.mem)
  have publicRegs : PublicFlow sboxPublicRegisters v call.cpu := ⟨rfl, fun _ _ => rfl⟩
  rw [sbox_leaf_public_trace publicRegs] at rights
  exact rights

attribute [local irreducible] executeSbox sboxEvents

set_option maxRecDepth 8192 in
theorem sbox_scheduled {base : BitVec 64} (call : SboxInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (sboxEvents call.cpu) out ∧
      call.platform.SystemExecution env (sboxEvents call.cpu) out ∧
      (sboxEvents call.cpu).length ≤ 72 + 242 * sboxOperations.length ∧ SboxCallResult call out ∧
      ∀ e ∈ sboxEvents call.cpu, ∀ a ∈ e, CallAccess (sboxScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have apart := sbox_separation_of_regions s call.stackAvailable call.dataValid call.apart
  obtain ⟨native, bound⟩ := sbox_leaf_native_observed base s call.pc (sbox_permissions call s rfl call.stackRead call.stackWrite call.dataRead call.dataWrite) call.code call.executable
  obtain ⟨value, zero, ret, stack, saved, _⟩ := sbox_leaf_effect s apart
  have untouched (r : Reg) (member : r ∈ sboxUntouched) := sbox_keeps_untouched s r member
  have platform (r : Reg) (member : r = 3#5 ∨ r = 4#5) := native.keeps_platform_register call.code r member
  have frame (p : BitVec 64) (off : ¬(sboxStackRegion s).Contains p) (data : ¬(sboxDataRegion s).Contains p) :=
    sbox_leaf_frame s apart p (caller_outside_delta _ (stackRegion_valid _ _ call.stackAvailable) p off)
      (caller_outside_delta _ call.dataValid p data)
  generalize executeSbox s = serial at native value zero ret stack saved untouched platform frame
  have allowed := sbox_owned call
  obtain ⟨out, path, same⟩ := native.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (allowed e he a ha))
    (fun r i fit => .inl ⟨r, i, by omega, rfl⟩)
  have observed (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, path, call.platform.execute_preserves_system call.code path (fun _ h => .inl h) allowed, bound,
    ⟨(observed _).trans zero, same.pc.symm.trans (ret.trans (aligned_link _ call.link)), (observed _).trans stack,
      fun i => (observed _).trans (saved i),
      fun r member => (observed _).trans (untouched r member),
      fun r reg => (observed _).trans (platform r reg), ?_, ?_⟩, allowed⟩
  · have sameWords : (fun i => out.mem.read64 (laneAddress s i)) = (fun i => serial.mem.read64 (laneAddress s i)) := by
      funext i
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
  stepBound _ := 6122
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
