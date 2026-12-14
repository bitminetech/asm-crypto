import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.AES128CTR.RISCV64EncryptGeometry
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg BorrowAgreement memoryEvent)
open Crypto.Reference (AES128Schedule)
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot within_scope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_exec restricted_read8)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (PublicFlow savedBase callerLeave)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open EthLib.Cryptography.Aes (cipher roundKey)

def encrypt4Scope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (encryptKeyRegion s).Contains p ∨ codeBytes base p ∨ (constantRegion base).Contains p
  exclusive p := (encryptStackRegion s).Contains p ∨ (encryptDataRegion s).Contains p

structure Encrypt4Invocation (base : BitVec 64) where
  cpu : CPU
  schedule : AES128Schedule
  regions : Encrypt4Regions base cpu
  apart : Encrypt4Separation base cpu
  pc : cpu.pc = encryptPC base 0
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  returnOutside : ¬(⟨CtrRoutine.encrypt.address base, byteLength encrypt4Instructions⟩ : Region).Contains (cpu.reg 1#5)
  ownership : ∀ p, (encrypt4Scope base cpu).exclusive p → ¬(encrypt4Scope base cpu).shared p
  platform : CtrBoard base cpu (encrypt4Scope base cpu)
  represented : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encrypt4Keys cpu r) b = roundKey (Nr := 10) schedule r.val (by omega)

structure Encrypt4Result {base : BitVec 64} (call : Encrypt4Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  link : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  blocks : ∀ b : Fin 4, blockInWords (readPlanesAt out (encrypt4Buffer call.cpu)) b =
    cipher 10 call.schedule (blockInWords (readPlanesAt call.cpu (encrypt4Buffer call.cpu)) b)
  frame : ∀ p, (encrypt4Scope base call.cpu).protected p → ¬(encryptStackRegion call.cpu).Contains p →
    ¬(encryptDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem encrypt4_invocation_access {base : BitVec 64} (call : Encrypt4Invocation base) : Encrypt4Access call.cpu :=
  encrypt4_access_of_regions base call.cpu call.pc call.aligned call.apart

def Encrypt4Invocation.Environment {base : BitVec 64} (call : Encrypt4Invocation base) := CtrEnvironment (encrypt4Scope base call.cpu)

private theorem encrypt4_owned {base : BitVec 64} (c : Encrypt4Invocation base) :
    ∀ e ∈ encryptEvents c.cpu, ∀ a ∈ e, CallAccess (encrypt4Scope base c.cpu) (memoryEvent a) := by
  let scope := encrypt4Scope base c.cpu
  let v := c.cpu.write (restrictMem scope c.cpu.mem)
  have executable : CodeExecutable base v := by
    intro r
    refine ⟨(c.executable r).align, ?_⟩
    change (restrictMem scope c.cpu.mem).canExec (r.address base) (byteLength r.bytes) = true
    have held (i : Nat) (hi : i < byteLength r.bytes) :
        scope.protected (r.address base + BitVec.ofNat 64 i) := .inl (.inr (.inl ⟨r, i, by omega, rfl⟩))
    rw [restricted_exec held]
    exact (c.executable r).executable
  have code : CtrCodeLoaded base v.mem := by
    refine ⟨?_, ?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 scope c.cpu.mem _)).trans (c.code.bytes r i hi)
    · intro r i hi
      have ex := Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _ |>.mp (executable r).executable i hi
      change (v.mem.perm _).x = true at ex
      simp [ex]
  have direction (inv : Bool) :
      (Access.read (bitsliceDirectionAddress base inv) .double).permitted v.mem = true := by
    have held (i : Nat) (hi : i < 8) : scope.protected (bitsliceDirectionAddress base inv + BitVec.ofNat 64 i) :=
      .inl (.inr (.inr (bitslice_direction_byte base inv c.apart.literalsValid ⟨i, hi⟩)))
    have h := c.regions.direction inv
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes] at h ⊢
    unfold v
    change (_ && (restrictMem scope c.cpu.mem).canRead _ 8) = true
    rw [Crypto.BlsFp6Mul.RISCV64.restricted_read held]
    exact h
  let regions : Encrypt4Regions base v :=
    { c.regions with
      stackRead := fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.stackRead p h)
      stackWrite := fun p h => restrict_byte_write (.inl h) (c.regions.stackWrite p h)
      keyRead := fun p h => restrict_byte_read (.inl (.inl h)) (c.regions.keyRead p h)
      dataRead := fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.dataRead p h)
      dataWrite := fun p h => restrict_byte_write (.inr h) (c.regions.dataWrite p h)
      direction := direction }
  have apart : Encrypt4Separation base v :=
    { c.apart with loaded := ⟨fun i => (restricted_read8 scope _ _).trans (c.apart.loaded.bytes i)⟩ }
  have access := encrypt4_access_of_regions base v c.pc c.aligned apart
  have observed := (encrypt4_observed base v c.pc c.aligned access
    (encrypt_permissions_of_regions v regions) code executable).1
  have rights := observed.borrowed_accesses (restricted_scope scope c.cpu.mem)
  have same := encrypt4_public_trace base (s := v) (t := c.cpu) ⟨rfl, fun _ _ => rfl⟩
    c.pc c.aligned access (encrypt4_invocation_access c)
  rwa [same] at rights

private theorem encrypt4_leave_preserves_return_word (s : CPU) :
    (Crypto.Poly1305.RISCV64.execute (callerLeave 0) s).reg 10#5 = s.reg 10#5 := by
  rw [← run_core]
  exact run_keeps_register _ _ _ (by decide +kernel)

attribute [local irreducible] encrypt4Rounds executeBitslice

theorem encrypt4_status_zero (s : CPU) : (executeEncrypt4 s).reg 10#5 = 0#64 := by
  have zero (u : CPU) : (executeBitslice u).reg 10#5 = 0#64 := by
    unfold executeBitslice
    rw [run_keeps_register leafLeaveCode _ 10#5 (by decide +kernel)]
    exact (bitslice_core_effect (runDecoded leafEnterCode u)).2.2.2.2
  unfold executeEncrypt4
  rw [encrypt4_leave_preserves_return_word]
  exact zero (encryptInverseEntry (encrypt4Rounds s))

attribute [local irreducible] executeEncrypt4 encryptEvents

set_option maxRecDepth 8192 in
theorem encrypt4_scheduled {base : BitVec 64} (call : Encrypt4Invocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (encryptEvents call.cpu) out ∧
      (encryptEvents call.cpu).length ≤ encrypt4Budget ∧ Encrypt4Result call out ∧
      ∀ e ∈ encryptEvents call.cpu, ∀ a ∈ e, CallAccess (encrypt4Scope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have access := encrypt4_invocation_access call
  obtain ⟨native, bound⟩ := encrypt4_observed base s call.pc call.aligned access
    (encrypt_permissions_of_regions s call.regions) call.code call.executable
  have effect := encrypt4_leaf_effect base s call.pc call.aligned call.link access
  have status := encrypt4_status_zero s
  have rights := encrypt4_owned call
  generalize executeEncrypt4 s = serial at native effect status
  obtain ⟨value, ret, sp, saved, frame⟩ := effect
  obtain ⟨out, run, same⟩ := native.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (rights e he a ha))
    (fun r i fit => .inl (.inr (.inl ⟨r, i, by omega, rfl⟩)))
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, run, bound, ⟨(reg _).trans status, same.pc.symm.trans ret, (reg _).trans sp, fun i => (reg _).trans (saved i),
    fun r platform => (reg r).trans (native.keeps_platform_register call.code r platform), ?_, ?_⟩, rights⟩
  · intro b
    have planes : readPlanesAt out (encrypt4Buffer s) = readPlanesAt serial (encrypt4Buffer s) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have here := caller_region_contains_offset _ call.regions.dataValid (8 * i.val + j.val) (by
        change 8 * i.val + j.val < 64
        have := i.isLt
        have := j.isLt
        omega)
      apply (same.memory _ (.inr (.inr ?_))).symm
      simpa only [mixLaneAddress, encryptDataRegion, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [planes, value]
    exact encryptWords_block _ _ _ b (fun r => call.represented r b)
  · intro p owned stack output
    have off := caller_outside_delta _ (stackRegion_valid _ _ call.regions.available) p stack
    have floor : (encryptStackRegion s).base = savedBase s - 320#64 := by
      change s.reg 2#5 - 432#64 = s.reg 2#5 - 112#64 - 320#64
      rw [BitVec.sub_sub]
      rfl
    change 432 ≤ (p - (encryptStackRegion s).base).toNat at off
    rw [floor] at off
    exact (same.memory p owned).symm.trans (frame p (caller_outside_delta _ call.regions.dataValid p output) off)

theorem encrypt4_sail_execution {base : BitVec 64} (call : Encrypt4Invocation base)
    (env : call.Environment) {events : List (List Access)} {out : CPU}
    (run : CtrScheduledRun base env.schedule 0 call.cpu events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (encrypt4Scope base call.cpu) (memoryEvent a)) :
    call.platform.SystemExecution env events out :=
  call.platform.execute_preserves_system call.code run (fun _ h => .inl (.inr (.inl h))) rights

def encrypt4Specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Encrypt4Invocation
  Environment := Encrypt4Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => encrypt4Scope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Encrypt4Result
  stepBound _ := encrypt4Budget
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.SystemExecution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.SystemExecution env events out
  samePublic a b := PublicFlow encryptPublicRegisters a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace aes128_encrypt4

def requirements : Stateless.Requirements := encrypt4Specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encrypt4Specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := encrypt4_scheduled call env
    refine ⟨out, _, ⟨ran, encrypt4_sail_execution call env ran rights⟩, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, rightsA⟩ := encrypt4_scheduled a envA
    obtain ⟨outB, traceB, _, _, rightsB⟩ := encrypt4_scheduled b envB
    have sameTrace := encrypt4_public_trace base same.1 a.pc a.aligned
      (encrypt4_invocation_access a) (encrypt4_invocation_access b)
    have sailA := encrypt4_sail_execution a envA traceA rightsA
    have sailB := encrypt4_sail_execution b envB traceB rightsB
    rw [← sameTrace] at traceB sailB
    exact ⟨outA, outB, encryptEvents a.cpu, profile.traceCost (encryptEvents a.cpu),
      ⟨traceA.costed profile, sailA⟩, ⟨traceB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost ran
    exact ⟨ran.1.erase, ran.2⟩

end aes128_encrypt4
end Crypto.AES128CTR.RISCV64
