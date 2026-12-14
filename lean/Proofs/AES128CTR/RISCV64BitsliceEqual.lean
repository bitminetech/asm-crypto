import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64WordRegions
import Proofs.AES128CTR.RISCV64BitsliceReplay
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.BitsliceReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.HMACSHA256.RISCV64 (within_scope aligned_link)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_exec restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength)

def bitsliceDirectionRegion (s : CPU) : Region := ⟨s.reg 11#5, 8⟩

def bitsliceScope (base : Address) (s : CPU) : BorrowScope where
  shared p := codeBytes base p ∨ (bitsliceDirectionRegion s).Contains p
  exclusive p := (stackRegion (s.reg 2#5) 16).Contains p ∨ (planeRegion (s.reg 10#5)).Contains p

structure BitsliceInvocation (base : Address) where
  cpu : CPU
  pc : cpu.pc = CtrRoutine.bitslice.address base
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  aligned : base.toNat % 2 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 16 ≤ (cpu.reg 2#5).toNat
  dataAligned : (cpu.reg 10#5).toNat % 8 = 0
  dataExtent : (planeRegion (cpu.reg 10#5)).Valid
  stackData : (stackRegion (cpu.reg 2#5) 16).Disjoint (planeRegion (cpu.reg 10#5))
  stackCode : ∀ p, (stackRegion (cpu.reg 2#5) 16).Contains p → ¬codeBytes base p
  dataCode : ∀ p, (planeRegion (cpu.reg 10#5)).Contains p → ¬codeBytes base p
  stackRead : ∀ p, (stackRegion (cpu.reg 2#5) 16).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion (cpu.reg 2#5) 16).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (planeRegion (cpu.reg 10#5)).Contains p → cpu.mem.canRead p 1 = true
  dataWrite : ∀ p, (planeRegion (cpu.reg 10#5)).Contains p → cpu.mem.canWrite p 1 = true
  directionValid : (bitsliceDirectionRegion cpu).Valid
  directionAligned : (cpu.reg 11#5).toNat % 8 = 0
  stackDirection : (stackRegion (cpu.reg 2#5) 16).Disjoint (bitsliceDirectionRegion cpu)
  dataDirection : (planeRegion (cpu.reg 10#5)).Disjoint (bitsliceDirectionRegion cpu)
  directionRead : ∀ p, (bitsliceDirectionRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  returnOutside : ¬(⟨CtrRoutine.bitslice.address base, byteLength bitsliceInstructions⟩ : Region).Contains (cpu.reg 1#5)
  platform : CtrBoard base cpu (bitsliceScope base cpu)

def BitsliceInvocation.Environment {base : Address} (c : BitsliceInvocation base) :=
  CtrEnvironment (bitsliceScope base c.cpu)

private theorem BitsliceInvocation.grants {base : Address} (c : BitsliceInvocation base) (m : Arm64.Memory)
    (stackRead : ∀ p, (stackRegion (c.cpu.reg 2#5) 16).Contains p → m.canRead p 1 = true)
    (stackWrite : ∀ p, (stackRegion (c.cpu.reg 2#5) 16).Contains p → m.canWrite p 1 = true)
    (dataRead : ∀ p, (planeRegion (c.cpu.reg 10#5)).Contains p → m.canRead p 1 = true)
    (dataWrite : ∀ p, (planeRegion (c.cpu.reg 10#5)).Contains p → m.canWrite p 1 = true)
    (directionRead : ∀ p, (bitsliceDirectionRegion c.cpu).Contains p → m.canRead p 1 = true) :
    BitslicePermissions (c.cpu.write m) := by
  have stack := stackRegion_valid _ _ c.stackAvailable
  have stackAlign : (stackRegion (c.cpu.reg 2#5) 16).base.toNat % 8 = 0 := by
    have aligned := stackRegion_aligned _ 16 c.stackAligned (by decide) c.stackAvailable
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact word_region_read _ _ stack stackRead _ (by
      change 8 * i.val + 8 ≤ 16
      have := i.isLt
      omega) stackAlign (by omega)
  · intro i
    exact word_region_write _ _ stack stackWrite _ (by
      change 8 * i.val + 8 ≤ 16
      have := i.isLt
      omega) stackAlign (by omega)
  · intro i
    exact word_region_read _ _ c.dataExtent dataRead _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega) c.dataAligned (by omega)
  · simpa only [bitsliceDirectionRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      word_region_read (c.cpu.write m) (bitsliceDirectionRegion c.cpu) c.directionValid directionRead 0
        (by change 0 + 8 ≤ 8; decide) c.directionAligned (by decide)
  · intro i
    exact word_region_write _ _ c.dataExtent dataWrite _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega) c.dataAligned (by omega)

/-- The platform registers and callee-saved registers that the leaf never writes. -/
def bitsliceUntouched : List Reg := [3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

private def possibleOps :=
  leafEnterCode ++ maskSetupCode ++ loadBitsliceArguments ++ [beforeBitslice] ++ byteTransposeCode ++
    bitTransposeCode ++ [afterBitslice] ++ storeBitsliceResult ++ leafLeaveCode

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem keep_other_saved (s : CPU) (r : Reg) (preserve : r ∈ bitsliceUntouched) :
    (executeBitslice s).reg r = s.reg r := by
  have checked :
      bitsliceUntouched.all (fun r => possibleOps.all (fun op => decide (op.registerTarget ≠ some r))) = true := by
    decide +kernel
  have all (op : Op) (h : op ∈ possibleOps) : op.registerTarget ≠ some r :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r preserve) op h)
  have code (ops : List Op) (subset : ∀ op ∈ ops, op ∈ possibleOps) (t : CPU) :
      (runDecoded ops t).reg r = t.reg r :=
    run_keeps_register ops t r (fun op h => all op (subset op h))
  have enter := code leafEnterCode (by intro op h; simp [possibleOps, h])
  have masks := code maskSetupCode (by intro op h; simp [possibleOps, h])
  have loads := code loadBitsliceArguments (by intro op h; simp [possibleOps, h])
  have bytes := code byteTransposeCode (by intro op h; simp [possibleOps, h])
  have bits := code bitTransposeCode (by intro op h; simp [possibleOps, h])
  have stores := code storeBitsliceResult (by intro op h; simp [possibleOps, h])
  have exit := code leafLeaveCode (by intro op h; simp [possibleOps, h])
  have first (t : CPU) : (beforeTranspose t).reg r = t.reg r := by
    have branch := beforeBitslice.keeps_register t r (all _ (by simp [possibleOps]))
    unfold beforeTranspose
    split
    · exact branch
    · exact (bytes _).trans branch
  have last (t : CPU) : (afterTranspose t).reg r = t.reg r := by
    have branch := afterBitslice.keeps_register t r (all _ (by simp [possibleOps]))
    unfold afterTranspose
    split
    · exact (bytes _).trans branch
    · exact branch
  unfold executeBitslice executeBitsliceCore transformBitslice
  rw [exit, stores, last, bits, first, loads, masks, enter]

def bitsliceWords (s : CPU) (address : Address) : Words :=
  fun i => s.mem.read64 (mixLaneAddress address i)

structure BitsliceResult {base : Address} (c : BitsliceInvocation base) (out : CPU) : Prop where
  output : bitsliceWords out (c.cpu.reg 10#5) =
    Crypto.Reference.aes128Bitslice (c.cpu.mem.read64 (c.cpu.reg 11#5) != 0#64) (bitsliceWords c.cpu (c.cpu.reg 10#5))
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved0 : out.reg 8#5 = c.cpu.reg 8#5
  saved1 : out.reg 9#5 = c.cpu.reg 9#5
  saved : ∀ r ∈ bitsliceUntouched, out.reg r = c.cpu.reg r
  outside : ∀ p, (bitsliceScope base c.cpu).protected p →
    ¬(stackRegion (c.cpu.reg 2#5) 16).Contains p → ¬(planeRegion (c.cpu.reg 10#5)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem bitslice_status_zero (s : CPU) : (executeBitslice s).reg 10#5 = 0#64 := by
  unfold executeBitslice
  rw [run_keeps_register leafLeaveCode _ 10#5 (by decide +kernel)]
  exact (bitslice_core_effect (runDecoded leafEnterCode s)).2.2.2.2

private theorem BitsliceInvocation.separation {base : Address} (c : BitsliceInvocation base) :
    BitsliceLeafSeparation c.cpu :=
  bitslice_separation_of_regions c.cpu c.stackAvailable c.dataExtent c.stackData c.directionValid c.stackDirection

private theorem bitslice_owned {base : Address} (c : BitsliceInvocation base) :
    ∀ e ∈ bitsliceEvents c.cpu, ∀ a ∈ e, CallAccess (bitsliceScope base c.cpu) (memoryEvent a) := by
  let scope := bitsliceScope base c.cpu
  let v := c.cpu.write (restrictMem scope c.cpu.mem)
  have executable : CodeExecutable base v := by
    intro r
    refine ⟨(c.executable r).align, ?_⟩
    change (restrictMem scope c.cpu.mem).canExec (r.address base) (byteLength r.bytes) = true
    have held (i : Nat) (hi : i < byteLength r.bytes) :
        scope.protected (r.address base + BitVec.ofNat 64 i) := .inl (.inl ⟨r, i, by omega, rfl⟩)
    rw [restricted_exec held]
    exact (c.executable r).executable
  have loaded : CtrCodeLoaded base v.mem := by
    refine ⟨?_, ?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 scope c.cpu.mem _)).trans (c.code.bytes r i hi)
    · intro r i hi
      have ex := Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _ |>.mp (executable r).executable i hi
      change (v.mem.perm _).x = true at ex
      simp [ex]
  have grants : BitslicePermissions v := c.grants _
    (fun p h => restrict_byte_read (.inr (.inl h)) (c.stackRead p h))
    (fun p h => restrict_byte_write (.inl h) (c.stackWrite p h))
    (fun p h => restrict_byte_read (.inr (.inr h)) (c.dataRead p h))
    (fun p h => restrict_byte_write (.inr h) (c.dataWrite p h))
    (fun p h => restrict_byte_read (.inl (.inr h)) (c.directionRead p h))
  have native := (bitslice_native_observed base v c.pc grants loaded executable).1
  have rights := native.borrowed_accesses (restricted_scope scope c.cpu.mem)
  have publicRegs : PublicFlow bitslicePublicRegs v c.cpu := ⟨rfl, fun _ _ => rfl⟩
  rw [bitslice_public_trace publicRegs (by
    dsimp only
    rw [bitslice_entered_direction v (bitslice_separation_of_regions v c.stackAvailable c.dataExtent c.stackData c.directionValid c.stackDirection), bitslice_entered_direction c.cpu c.separation]
    exact restricted_read64 scope c.cpu.mem _)] at rights
  exact rights

attribute [local irreducible] executeBitslice bitsliceEvents

set_option maxRecDepth 8192 in
theorem scheduled_bitslice {base : Address} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (bitsliceEvents c.cpu) out ∧
      c.platform.SystemExecution env (bitsliceEvents c.cpu) out ∧
      (bitsliceEvents c.cpu).length ≤ bitsliceInstructions.length ∧ BitsliceResult c out ∧
      ∀ e ∈ bitsliceEvents c.cpu, ∀ a ∈ e, CallAccess (bitsliceScope base c.cpu) (memoryEvent a) := by
  have native := bitslice_native_observed base c.cpu c.pc (c.grants _ c.stackRead c.stackWrite c.dataRead c.dataWrite c.directionRead) c.code c.executable
  have effect := bitslice_leaf_effect c.cpu c.separation
  have saved := keep_other_saved c.cpu
  have status := bitslice_status_zero c.cpu
  dsimp only at effect
  generalize executeBitslice c.cpu = serial at native effect saved status
  obtain ⟨run, bound⟩ := native
  obtain ⟨written, returns, stack, saved0, saved1⟩ := effect
  have code (p : Address) (h : codeBytes base p) : (bitsliceScope base c.cpu).protected p := .inl (.inl h)
  have accesses := bitslice_owned c
  obtain ⟨out, ran, same⟩ := run.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (accesses e he a ha))
    (fun r i fit => .inl (.inl ⟨r, i, by omega, rfl⟩))
  have reg (r : Reg) : out.reg r = serial.reg r := by simp [CPU.reg, same.registers]
  have memory := c.platform.execute_preserves_system c.code ran code accesses
  refine ⟨out, ran, memory, bound, ⟨?_, (reg _).trans status, same.pc.symm.trans (returns.trans (aligned_link _ c.link)),
    (reg _).trans stack, (reg _).trans saved0, (reg _).trans saved1, fun r h => (reg r).trans (saved r h), ?_⟩, accesses⟩
  · funext i
    have preserved : bitsliceWords out (c.cpu.reg 10#5) i = bitsliceWords serial (c.cpu.reg 10#5) i :=
      read64_eq_of_cells _ (fun j => (same.memory _ (.inr (.inr (plane_region_byte _ c.dataExtent i j)))).symm)
    rw [preserved]
    unfold bitsliceWords mixLaneAddress
    rw [written, write_lanes_agree, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have idx : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [idx]
    exact congrFun (bitslice_mode_reference (bitsliceWords c.cpu (c.cpu.reg 10#5)) (c.cpu.mem.read64 (c.cpu.reg 11#5))) i
  · intro p held outsideStack outsideData
    exact (same.memory p held).symm.trans (by
      rw [written, write_lanes_agree,
        writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.dataExtent p outsideData)]
      exact writeWords_outside _ _ _ _ _
        (caller_outside_delta _ (stackRegion_valid _ _ c.stackAvailable) p outsideStack))

def bitsliceSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := BitsliceInvocation
  Environment := BitsliceInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} c => bitsliceScope base c.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := BitsliceResult
  stepBound := fun _ => bitsliceInstructions.length
  scheduled := fun {base} c env events out => CtrScheduledRun base env.schedule 0 c.cpu events out ∧
    c.platform.SystemExecution env events out
  costed := fun {base} c env profile events out cost => CtrCostedRun base profile env.schedule 0 c.cpu events out cost ∧
    c.platform.SystemExecution env events out
  samePublic a b := PublicFlow bitslicePublicRegs a.cpu b.cpu ∧
    a.cpu.mem.read64 (a.cpu.reg 11#5) = b.cpu.mem.read64 (b.cpu.reg 11#5)

namespace aes128_bitslice

def requirements : Stateless.Requirements := bitsliceSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine bitsliceSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, sail, bound, result, accesses⟩ := scheduled_bitslice call env
    refine ⟨out, _, ⟨ran, sail⟩, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact accesses e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, sailA, _, _, _⟩ := scheduled_bitslice a envA
    obtain ⟨outB, runB, sailB, _, _, _⟩ := scheduled_bitslice b envB
    have trace := bitslice_public_trace same.1 (by
      dsimp only
      rw [bitslice_entered_direction a.cpu a.separation, bitslice_entered_direction b.cpu b.separation]
      exact same.2)
    rw [← trace] at runB sailB
    exact ⟨outA, outB, _, _, ⟨runA.costed profile, sailA⟩, ⟨runB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost ran
    exact ⟨ran.1.erase, ran.2⟩

#print axioms equal

end aes128_bitslice
end Crypto.AES128CTR.RISCV64
