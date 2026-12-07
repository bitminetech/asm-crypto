import Proofs.P256PointLoad.RISCVArithmetic
import Proofs.P256PointLoad.OtherParsing
import Proofs.P256PointLoad.OtherCoordinateStores

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op execute dataEvents data_grants_of_events)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.ARM64 (Slot SlotValues setSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 18500
set_option maxHeartbeats 10500000

def storeOffset (second : Bool) : Nat := if second then 800 else 422

def storeAt (second : Bool) : List Op := storeCoordinate (BitVec.ofNat 64 (coordinateOffset second))

theorem coordinate_condition {base : Addr} {c : Invocation base} {s : CPU} {events}
    (history : Native c c.cpu events s) (state : Engine c s) (second : Bool) :
    (digestWords s.mem (s.reg 18 + BitVec.ofNat 64 (inputOffset second))).value =
      coordinateNumber c.cpu.mem (inputAt c.cpu).base second ∧ (modulusWordsAt s).value = prime := by
  have same := read_be_limbs_on c.inputValid history.keeps_input (inputOffset second)
    (by change inputOffset second + 32 ≤ 65; cases second <;> decide)
  have modulus := read_limbs_on c.tableValid history.keeps_table 0 (by change 32 ≤ 304; decide)
  rw [BitVec.add_zero] at modulus
  refine ⟨?_, ?_⟩
  · rw [state.input, same]
    rfl
  · unfold modulusWordsAt
    rw [state.pool]
    change (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (tableAt base).base).value = prime
    rw [modulus]
    exact (congrArg Words.value c.prime).trans prime_words_value

theorem take_check_observed {base : Addr} {c : Invocation base} {s : CPU} {trace}
    (history : Native c c.cpu trace s) (engine : Engine c s) (second : Bool)
    (site : s.pc = base + BitVec.ofNat 64 (checkOffset second)) :
    let out := execute (coordinatePath second) s
    Native c s (coordinateTrace second s) out ∧ Engine c out ∧
      out.pc = base + (if coordinateNumber c.cpu.mem (inputAt c.cpu).base second < prime
                       then BitVec.ofNat 64 (storeOffset second) else 1012#64) ∧
      (comparisonWords out).value = coordinateNumber c.cpu.mem (inputAt c.cpu).base second ∧
      out.reg 10 = 5#64 ∧ out.mem = s.mem := by
  obtain ⟨path, next, checked⟩ := take_coordinate_observed engine second site
  obtain ⟨value, modulus⟩ := coordinate_condition history engine second
  refine ⟨path, next, ?_, (congrArg Words.value checked.words).trans value, checked.status, checked.memory⟩
  rw [checked.pc, site, value, modulus]
  by_cases bound : coordinateNumber c.cpu.mem (inputAt c.cpu).base second < prime
  · simp only [if_pos bound]
    cases second <;> simp [checkOffset, storeOffset, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [if_neg bound]
    cases second <;> simp [checkOffset, rejectOffset, BitVec.add_assoc, BitVec.reduceAdd]

theorem take_check {base : Addr} {c : Invocation base} {s : CPU} {trace}
    (history : Native c c.cpu trace s) (engine : Engine c s) (second : Bool)
    (site : s.pc = base + BitVec.ofNat 64 (checkOffset second)) :
    let out := execute (coordinatePath second) s
    ∃ events, Native c s events out ∧ Engine c out ∧
      out.pc = base + (if coordinateNumber c.cpu.mem (inputAt c.cpu).base second < prime
                       then BitVec.ofNat 64 (storeOffset second) else 1012#64) ∧
      (comparisonWords out).value = coordinateNumber c.cpu.mem (inputAt c.cpu).base second ∧
      out.reg 10 = 5#64 ∧ out.mem = s.mem :=
  ⟨_, take_check_observed history engine second site⟩

theorem store_events (s : CPU) (second : Bool) :
    dataEvents (storeAt second) s = ([0, 8, 16, 24] : List Nat).map
      (fun off => Access.write (s.reg 2 + BitVec.ofNat 64 (coordinateOffset second) + BitVec.ofNat 64 off) .double) := by
  cases second <;> simp [storeAt, coordinateOffset, storeCoordinate, storeWord, dataEvents,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_write,
    BitVec.add_assoc]

def storeTrace (second : Bool) (s : CPU) : List (List Access) :=
  Crypto.AES128CTR.RISCV64.observations ((storeAt second).map Crypto.AES128CTR.RISCV64.Op.core) s

theorem take_store_observed {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) (second : Bool)
    (site : s.pc = base + BitVec.ofNat 64 (storeOffset second)) {known : SlotValues} {value : Nat}
    (slots : (workAt c.cpu).Holds s.mem known) (number : (comparisonWords s).value = value) (bound : value < prime) :
    let out := execute (storeAt second) s
    Native c s (storeTrace second s) out ∧ Engine c out ∧
      out.pc = base + (if second then 808#64 else 430#64) ∧
      (workAt c.cpu).Holds out.mem (setSlot known (coordinateSlot second) value) := by
  have checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment frameImage (storeOffset second)
      ((storeAt second).map Crypto.AES128CTR.RISCV64.Op.core) = true := by cases second <;> decide +kernel
  have address : ((workAt c.cpu).slot (coordinateSlot second)).base =
      s.reg 2 + BitVec.ofNat 64 (coordinateOffset second) := by
    cases second <;> exact slot_address engine _
  have data := data_grants_of_events (storeAt second) s (fun event present => by
    rw [store_events] at present
    obtain ⟨off, index, rfl⟩ := List.mem_map.mp present
    have fits : ∀ offset ∈ ([0, 8, 16, 24] : List Nat), offset % 8 = 0 ∧ offset + 8 ≤ 32 := by decide +kernel
    rw [← address]
    exact write_slot engine.geometry _ off (fits off index).1 (fits off index).2)
  have run := parent_observed engine.geometry site checked data
  have effect := store_coordinate_effect s (BitVec.ofNat 64 (coordinateOffset second))
  let out := execute (storeAt second) s
  have registers (r : Crypto.RISCV64.Reg) : out.reg r = s.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show out.regs = s.regs from effect.registers]
  have memory : out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs s.mem
      ((workAt c.cpu).slot (coordinateSlot second)).base (comparisonWords s) := by
    rw [address]
    exact effect.memory
  refine ⟨run, ⟨run.keeps_geometry engine.geometry, (registers 18).trans engine.input,
    (registers 9).trans engine.output, (registers 27).trans engine.pool, (registers 2).trans engine.stack, ?_⟩, ?_, ?_⟩
  · intro p held
    have gap := caller_outside_delta _ ((work_valid c).slot (coordinateSlot second)) p
      (fun inside => saved_apart c _ p ⟨inside, held⟩)
    rw [memory]
    exact (writeWords_outside _ _ _ 4 p gap).trans (engine.saved p held)
  · rw [show out.pc = _ from effect.pc, site]
    cases second <;> simp [storeOffset, BitVec.add_assoc, BitVec.reduceAdd]
  · rw [memory]
    exact record_word (work_valid c) s.mem slots (coordinateSlot second) _ number bound

theorem take_store {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) (second : Bool)
    (site : s.pc = base + BitVec.ofNat 64 (storeOffset second)) {known : SlotValues} {value : Nat}
    (slots : (workAt c.cpu).Holds s.mem known) (number : (comparisonWords s).value = value) (bound : value < prime) :
    let out := execute (storeAt second) s
    ∃ events, Native c s events out ∧ Engine c out ∧
      out.pc = base + (if second then 808#64 else 430#64) ∧
      (workAt c.cpu).Holds out.mem (setSlot known (coordinateSlot second) value) :=
  ⟨_, take_store_observed engine second site slots number bound⟩

def parsedSlots (c : Invocation base) : SlotValues :=
  setSlot
    (setSlot initialSlots .localX (coordinateNumber c.cpu.mem (inputAt c.cpu).base false))
    .localY (coordinateNumber c.cpu.mem (inputAt c.cpu).base true)

theorem parse_accepted {base : Addr} (c : Invocation base)
    (tag : c.cpu.mem.read8 (inputAt c.cpu).base = 4#8)
    (xBound : coordinateNumber c.cpu.mem (inputAt c.cpu).base false < prime)
    (yBound : coordinateNumber c.cpu.mem (inputAt c.cpu).base true < prime) :
    ∃ events out, Native c c.cpu events out ∧ out.pc = base + 808#64 ∧
      Engine c out ∧ (workAt c.cpu).Holds out.mem (parsedSlots c) := by
  obtain ⟨prologue, first, engine, pc⟩ := started c
  rw [if_pos tag] at pc
  obtain ⟨xCheck, readX, engineX, posX, valX, _, memX⟩ := take_check first engine false pc
  rw [if_pos xBound] at posX
  obtain ⟨xStore, setX, afterX, nextX, slotsX⟩ :=
    take_store engineX false posX (initial_holds _ _) valX xBound
  have beforeY := (first.append readX).append setX
  obtain ⟨yCheck, readY, engineY, posY, valY, _, memY⟩ := take_check beforeY afterX true nextX
  rw [if_pos yBound] at posY
  have priorX := slotsX
  rw [← memY] at priorX
  obtain ⟨yStore, setY, afterY, nextY, slotsY⟩ := take_store engineY true posY priorX valY yBound
  exact ⟨((prologue ++ xCheck) ++ xStore) ++ yCheck ++ yStore, _,
    (beforeY.append readY).append setY, nextY, afterY, slotsY⟩

theorem parse_rejected {base : Addr} (c : Invocation base)
    (tag : c.cpu.mem.read8 (inputAt c.cpu).base = 4#8)
    (outside : ¬coordinateNumber c.cpu.mem (inputAt c.cpu).base false < prime ∨
      ¬coordinateNumber c.cpu.mem (inputAt c.cpu).base true < prime) :
    ∃ events body out, Native c c.cpu events out ∧ Returned c.cpu body out ∧ out.reg 10 = 5#64 := by
  obtain ⟨prologue, first, engine, pc⟩ := started c
  rw [if_pos tag] at pc
  obtain ⟨xCheck, readX, engineX, posX, valX, statusX, _⟩ := take_check first engine false pc
  by_cases xBound : coordinateNumber c.cpu.mem (inputAt c.cpu).base false < prime
  · have yOutside := outside.resolve_left (fun invalid => invalid xBound)
    rw [if_pos xBound] at posX
    obtain ⟨xStore, setX, afterX, nextX, _⟩ := take_store engineX false posX (initial_holds _ _) valX xBound
    have beforeY := (first.append readX).append setX
    obtain ⟨yCheck, readY, engineY, posY, _, statusY, _⟩ := take_check beforeY afterX true nextX
    rw [if_neg yOutside] at posY
    obtain ⟨back, finish, returned⟩ := leave_native engineY posY
    exact ⟨_, _, _, (beforeY.append readY).append finish, returned, returned.status.trans statusY⟩
  · rw [if_neg xBound] at posX
    obtain ⟨back, finish, returned⟩ := leave_native engineX posX
    exact ⟨_, _, _, (first.append readX).append finish, returned, returned.status.trans statusX⟩

end Crypto.P256.PointLoad.RISCV64
