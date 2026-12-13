import Proofs.KzgValidateG1.RISCVGeometry
import Proofs.KzgValidateG1.RISCVLinkedBaseline

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.AES128CTR.RISCV64 (validAES)
open Crypto.ARM64.Imported (read8_of_cell)

inductive Event where
  | baseline (accesses : List Access)
  | halfword (pc address : Addr)
  deriving DecidableEq, Repr

def halfRead (address : Addr) : AccessEvent where
  reads p := ∃ j < 2, p = address + BitVec.ofNat 64 j
  writes _ := False
  releases _ := False
  changesProtection _ := False

def Event.accesses : Event → List AccessEvent
  | .baseline xs => xs.map memoryEvent
  | .halfword pc addr => [memoryEvent (.fetch pc 4), halfRead addr]

def Operation.observe : Operation → CPU → Event
  | .baseline op, s => .baseline (op.accesses s)
  | .loadUnsignedHalf _ src imm, s => .halfword s.pc (s.reg src + imm)

structure ScheduledStep {P : Addr → Prop} (env : MemorySchedule P)
    (op : Operation) (tick : Nat) (m : Machine) (s : CPU) (e : Event) (n : Machine) (t : CPU) : Prop where
  projected : ∃ ast, sailOperation (op.width, ast) = some op ∧
    stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) n
  observes : op.observe (s.write (env.advance tick s)) = e
  effect : op.step (s.write (env.advance tick s)) = t
  related : StateAgrees n t
  system : SystemRegistersAgree m n

private theorem livePlacement {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {base : Addr} {s : CPU} (code : ScheduledCode env riscvInstructions base s) :
    ScheduledCode env riscvInstructions base (s.write (env.advance tick s)) := by
  refine ⟨?_, ⟨code.place.window, code.executable tick s code.place.executable, code.place.packed⟩,
    code.held, code.executable⟩
  intro j hj
  have cell := (env.preserves tick s _ (code.held j hj)).symm
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (code.image j hj)

theorem scheduled_baseline {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {base : Addr} {offset tick : Nat} {m : Machine} {s : CPU} {op : Crypto.AES128CTR.RISCV64.Op}
    (site : DecodedBytes decodeChunk Operation.width riscvInstructions 0 offset (.baseline op))
    (pc : s.pc = base + BitVec.ofNat 64 offset) (even : s.pc.toNat % 2 = 0)
    (code : ScheduledCode env riscvInstructions base s)
    (board : ScalarBoard m) (state : StateAgrees m s)
    (valid : validAES op = true)
    (permissions : (op.accesses s).all (fun a => a.permitted (env.advance tick s)) = true)
    (owns : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (ram : ∀ p, scope.protected p → RAMWindow p 1) :
    ∃ n, ScheduledStep env (.baseline op) tick m s (.baseline (op.accesses s)) n
      (op.step (s.write (env.advance tick s))) := by
  let live := s.write (env.advance tick s)
  let resumed := resumeRAM m live.mem
  have access : op.accesses live = op.accesses s :=
    Crypto.AES128CTR.RISCV64.Op.accesses_agree op (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩
  have data : OperandMemory live (op.accesses live) :=
    ⟨by rw [access]; exact permissions,
      fun a member kind => data_window_of_scope (owns a (access ▸ member)) ram kind⟩
  have placed := livePlacement (tick := tick) code
  obtain ⟨ast, n, project, retire, related, sys⟩ :=
    linked_baseline (s := live) site (board.replaceRAM _) (resumeRAM_registers m s (env.advance tick s) state.regs) pc even
      placed.image placed.place data valid
  exact ⟨n, ⟨⟨ast,project,retire⟩, congrArg Event.baseline access, rfl, related, sys⟩⟩

theorem scheduled_halfword {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {base : Addr} {tick : Nat} {m : Machine} {s : CPU}
    (pc : s.pc = base + 48#64) (even : s.pc.toNat % 2 = 0) (aligned : (s.reg 9#5 + 2#64).toNat % 2 = 0)
    (code : ScheduledCode env riscvInstructions base s)
    (board : ScalarBoard m) (state : StateAgrees m s)
    (permissions : (env.advance tick s).canRead (s.reg 9#5 + 2#64) 2 = true)
    (owns : CallAccess scope (halfRead (s.reg 9#5 + 2#64)))
    (ram : ∀ p, scope.protected p → RAMWindow p 1) :
    ∃ n, ScheduledStep env (.loadUnsignedHalf 6 9 2) tick m s (.halfword s.pc (s.reg 9#5 + 2#64)) n
      ((Operation.loadUnsignedHalf 6 9 2).step (s.write (env.advance tick s))) := by
  let live := s.write (env.advance tick s)
  let a := s.reg 9#5 + 2#64
  have a0 := ram a (owns.1 a ⟨0, by decide, by simp [a]⟩)
  have a1 := ram (a + 1#64) (owns.1 _ ⟨1, by decide, rfl⟩)
  have data : RAMWindow a 2 := by
    have room := a0.2
    have toNat : (a + 1#64).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have endOfWord := a1.2
    rw [toNat] at endOfWord
    exact ⟨a0.1, by omega⟩
  have placed := livePlacement (tick := tick) code
  obtain ⟨n, retire, related, sys⟩ :=
    linked_halfword (s := live) (board.replaceRAM _) (resumeRAM_registers m s (env.advance tick s) state.regs) pc even
      placed.image placed.place data aligned permissions
  refine ⟨n, ⟨⟨.LOAD (2#12, .Regidx 9, .Regidx 6, true, 2), rfl, retire⟩, rfl, rfl, related, sys⟩⟩

#print axioms scheduled_baseline
#print axioms scheduled_halfword

end Crypto.KzgValidateG1.RISCV64
