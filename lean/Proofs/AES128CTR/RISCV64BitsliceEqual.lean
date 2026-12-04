import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.BitsliceReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions aligned_link)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def bitsliceScope (base : Address) (s : CPU) : BorrowScope where
  shared := codeBytes base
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
  permissions : ScopedPermissions (bitsliceScope base cpu) cpu.mem
  platform : CtrBoard base cpu (bitsliceScope base cpu)

def BitsliceInvocation.Environment {base : Address} (c : BitsliceInvocation base) :=
  CtrEnvironment (bitsliceScope base c.cpu)

private theorem BitsliceInvocation.grants {base : Address} (c : BitsliceInvocation base) :
    BitslicePermissions c.cpu := by
  have stack := stackRegion_valid _ _ c.stackAvailable
  have stackAlign : (stackRegion (c.cpu.reg 2#5) 16).base.toNat % 8 = 0 := by
    have aligned := stackRegion_aligned _ 16 c.stackAligned (by decide) c.stackAvailable
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact word_region_read _ _ stack c.stackRead _ (by
      change 8 * i.val + 8 ≤ 16
      have := i.isLt
      omega) stackAlign (by omega)
  · intro i
    exact word_region_write _ _ stack c.stackWrite _ (by
      change 8 * i.val + 8 ≤ 16
      have := i.isLt
      omega) stackAlign (by omega)
  · intro i
    exact word_region_read _ _ c.dataExtent c.dataRead _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega) c.dataAligned (by omega)
  · intro i
    exact word_region_write _ _ c.dataExtent c.dataWrite _ (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega) c.dataAligned (by omega)

/-- The platform registers and callee-saved registers that the leaf never writes. -/
def bitsliceUntouched : List Reg := [3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

private def possibleOps :=
  leafEnterCode ++ maskSetupCode ++ loadLanes ++ [beforeBitslice] ++ byteTransposeCode ++
    bitTransposeCode ++ [afterBitslice] ++ storeLanes ++ leafLeaveCode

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
  have loads := code loadLanes (by intro op h; simp [possibleOps, h])
  have bytes := code byteTransposeCode (by intro op h; simp [possibleOps, h])
  have bits := code bitTransposeCode (by intro op h; simp [possibleOps, h])
  have stores := code storeLanes (by intro op h; simp [possibleOps, h])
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
    Crypto.Reference.aes128Bitslice (c.cpu.reg 11#5 != 0#64) (bitsliceWords c.cpu (c.cpu.reg 10#5))
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved0 : out.reg 8#5 = c.cpu.reg 8#5
  saved1 : out.reg 9#5 = c.cpu.reg 9#5
  saved : ∀ r ∈ bitsliceUntouched, out.reg r = c.cpu.reg r
  outside : ∀ p, (bitsliceScope base c.cpu).protected p →
    ¬(stackRegion (c.cpu.reg 2#5) 16).Contains p → ¬(planeRegion (c.cpu.reg 10#5)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] executeBitslice bitsliceEvents

set_option maxRecDepth 8192 in
private theorem scheduled_bitslice {base : Address} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (bitsliceEvents c.cpu) out ∧
      c.platform.SystemExecution env (bitsliceEvents c.cpu) out ∧
      (bitsliceEvents c.cpu).length ≤ bitsliceInstructions.length ∧ BitsliceResult c out ∧
      ∀ e ∈ bitsliceEvents c.cpu, ∀ a ∈ e, CallAccess (bitsliceScope base c.cpu) (memoryEvent a) := by
  have native := bitslice_native_observed base c.cpu c.pc c.grants c.code c.executable
  have effect := bitslice_leaf_effect c.cpu (bitslice_separation_of_regions c.cpu c.stackAvailable c.dataExtent c.stackData)
  have saved := keep_other_saved c.cpu
  dsimp only at effect
  generalize executeBitslice c.cpu = serial at native effect saved
  obtain ⟨run, bound⟩ := native
  obtain ⟨written, returns, stack, saved0, saved1⟩ := effect
  have code (p : Address) (h : codeBytes base p) : (bitsliceScope base c.cpu).protected p := .inl h
  obtain ⟨out, ran, same, accesses⟩ := run.scheduled_borrowed c.permissions env code
  have reg (r : Reg) : out.reg r = serial.reg r := by simp [CPU.reg, same.registers]
  have memory := c.platform.execute_preserves_system c.code ran code accesses
  refine ⟨out, ran, memory, bound, ⟨?_, same.pc.symm.trans (returns.trans (aligned_link _ c.link)),
    (reg _).trans stack, (reg _).trans saved0, (reg _).trans saved1, fun r h => (reg r).trans (saved r h), ?_⟩, accesses⟩
  · funext i
    have preserved : bitsliceWords out (c.cpu.reg 10#5) i = bitsliceWords serial (c.cpu.reg 10#5) i :=
      read64_eq_of_cells _ (fun j => (same.memory _ (.inr (.inr (plane_region_byte _ c.dataExtent i j)))).symm)
    rw [preserved]
    unfold bitsliceWords mixLaneAddress
    rw [written, write_lanes_agree, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have idx : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [idx]
    exact congrFun (bitslice_mode_reference (bitsliceWords c.cpu (c.cpu.reg 10#5)) (c.cpu.reg 11#5)) i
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
  samePublic a b := PublicFlow bitslicePublicRegs a.cpu b.cpu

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
    rw [← bitslice_public_trace same] at runB sailB
    exact ⟨outA, outB, _, _, ⟨runA.costed profile, sailA⟩, ⟨runB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost ran
    exact ⟨ran.1.erase, ran.2⟩

#print axioms equal

end aes128_bitslice
end Crypto.AES128CTR.RISCV64
