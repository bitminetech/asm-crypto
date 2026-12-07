import Proofs.P256PointLoad.X86Arithmetic
import Proofs.P256PointLoad.OtherParsing
import Proofs.P256PointLoad.OtherCoordinateStores

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.ARM64 (Slot SlotValues setSlot)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents data_grants_of_events)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 18500
set_option maxHeartbeats 10500000

def storeOffset (second : Bool) : Nat := if second then 196 else 111

def storeWidth (second : Bool) : Nat := if second then 5 else 4

def storeAt (second : Bool) : List Instr :=
  storeCoordinate (BitVec.ofNat 64 (coordinateOffset second)) (storeWidth second)

theorem coordinate_condition {base : Val} {c : Invocation base} {s : Cpu} {events}
    (history : LinkedReplay (family base) c.authority c.cpu events s) (state : Engine c s) (second : Bool) :
    (digestWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 (inputOffset second))).value =
      coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second ∧ (modulusWordsAt s).value = prime := by
  have same := read_be_limbs_on c.readInput.valid (history_keeps_input history) (inputOffset second)
    (by change inputOffset second + 32 ≤ 65; cases second <;> decide)
  have modulus := read_limbs_on c.readConstants.valid (history_keeps_table history) 0 (by change 32 ≤ 304; decide)
  rw [BitVec.add_zero] at modulus
  refine ⟨?_, ?_⟩
  · rw [state.input, same]
    rfl
  · unfold modulusWordsAt
    rw [state.pool]
    simp only [byteView_read64]
    change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (tableAt base).base).value = prime
    rw [modulus, ← field_read_view, c.prime, prime_words_value]

theorem take_check_observed {base : Val} {c : Invocation base} {s : Cpu} {trace}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (checkOffset second)) :
    let out := execute (rangeCheck (inputOffset second) (rejectionOffset second)) s
    LinkedReplay (family base) c.authority s (coordinateTrace second s) out ∧ Engine c out ∧
      out.rip = base + (if coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second < prime
                        then BitVec.ofNat 64 (storeOffset second) else 494#64) ∧
      (limbs out).value = coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second ∧
      out.regs.get .rax = 5#64 ∧ out.mem = s.mem := by
  obtain ⟨path, next, checked⟩ := take_coordinate_observed engine second site
  obtain ⟨value, modulus⟩ := coordinate_condition history engine second
  refine ⟨path, next, ?_, (congrArg Words.value checked.words).trans value, checked.status, checked.memory⟩
  rw [checked.next, site, value, modulus]
  by_cases bound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second < prime
  · simp only [if_pos bound]
    cases second <;> simp [checkOffset, storeOffset, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [if_neg bound]
    cases second <;> simp [checkOffset, rejectionOffset, BitVec.add_assoc, BitVec.reduceAdd]

theorem take_check {base : Val} {c : Invocation base} {s : Cpu} {trace}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (checkOffset second)) :
    let out := execute (rangeCheck (inputOffset second) (rejectionOffset second)) s
    ∃ events, LinkedReplay (family base) c.authority s events out ∧ Engine c out ∧
      out.rip = base + (if coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second < prime
                        then BitVec.ofNat 64 (storeOffset second) else 494#64) ∧
      (limbs out).value = coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base second ∧
      out.regs.get .rax = 5#64 ∧ out.mem = s.mem :=
  ⟨_, take_check_observed history engine second site⟩

private theorem word_access (s : Cpu) (reg : GPR) (offset : Val) (len : Nat) :
    Crypto.Poly1305.X86_64.localAccesses s (storeWord reg offset len) =
      some [⟨true, s.regs.get .rsp + offset, 8⟩] := by
  simp [storeWord, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem store_events (s : Cpu) (second : Bool) (live : s.ms = none) :
    dataEvents (storeAt second) s = some (([0, 8, 16, 24] : List Nat).map
      (fun off => ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (coordinateOffset second) + BitVec.ofNat 64 off, 8⟩)) := by
  cases second <;>
    simp (config := {decide := true}) only [storeAt, storeWidth, coordinateOffset, Bool.false_eq_true,
      if_true, if_false, storeCoordinate, dataEvents, word_access, store_step, live,
      Option.bind_some, Option.map_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      BitVec.add_assoc, BitVec.reduceAdd]


def storeTrace (second : Bool) (s : Cpu) : List Crypto.X86_64.Event := parentTrace (storeAt second) s

theorem take_store_observed {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (storeOffset second)) {known : SlotValues} {value : Nat}
    (slots : (workAt c.cpu).Holds (byteView s.mem) known) (number : (limbs s).value = value) (bound : value < prime) :
    let out := execute (storeAt second) s
    LinkedReplay (family base) c.authority s (storeTrace second s) out ∧ Engine c out ∧
      out.rip = base + (if second then 216#64 else 130#64) ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known (coordinateSlot second) value) := by
  have checked : checkPath (storeOffset second) (storeAt second) = true := by cases second <;> decide +kernel
  have address : ((workAt c.cpu).slot (coordinateSlot second)).base =
      s.regs.get .rsp + BitVec.ofNat 64 (coordinateOffset second) := by
    cases second <;> exact slot_address engine _
  have data := data_grants_of_events (store_events s second engine.running) (fun event present => by
    obtain ⟨off, index, rfl⟩ := List.mem_map.mp present
    have fits : ∀ offset ∈ ([0, 8, 16, 24] : List Nat), offset + 8 ≤ 32 := by decide +kernel
    rw [← address]
    exact permits_write (slot_write c _) off 8 (fits off index))
  have fetch : Crypto.Poly1305.X86_64.CodeAuthority frameImage base c.authority :=
    ⟨(c.executable .parent).code, (c.executable .parent).separate⟩
  have effect := store_coordinate_effect s (BitVec.ofNat 64 (coordinateOffset second)) (storeWidth second) engine.running
  obtain ⟨events, replay⟩ := path_replay checked site (engine.images .parent) fetch data effect.live
  let out := execute (storeAt second) s
  have run : LinkedReplay (family base) c.authority s (storeTrace second s) out := by
    unfold storeTrace
    rw [← parent_trace replay]
    exact parent_linked replay
  have registers (r : GPR) : out.regs.get r = s.regs.get r := congrArg (fun regs : Regs => regs.get r) effect.registers
  have memory : byteView out.mem = Crypto.P256.ModAdd.ARM64.writeLimbs (byteView s.mem)
      ((workAt c.cpu).slot (coordinateSlot second)).base (limbs s) := by
    rw [address, show out.mem = _ from effect.memory]
    exact Crypto.P256.ModMul.X86_64.write_bytes s.mem _ (limbs s)
  refine ⟨run, ⟨fun image => run.keeps_code (c.executable image) (engine.images image),
    (registers .rbp).trans engine.input, (registers .rbx).trans engine.output, (registers .r15).trans engine.pool,
    (registers .rsp).trans engine.stack, effect.live, ?_⟩, ?_, ?_⟩
  · intro p held
    have gap := caller_outside_delta _ ((work_valid c).slot (coordinateSlot second)) p
      (fun inside => saved_apart c _ p ⟨inside, held⟩)
    rw [← byteView_read out.mem p, memory]
    exact (Crypto.ARM64.Imported.read8_of_cell _ (writeWords_outside _ _ _ 4 p gap)).trans (engine.saved p held)
  · rw [show out.rip = _ from effect.pc, site]
    cases second <;> simp [storeOffset, storeWidth, BitVec.add_assoc, BitVec.reduceAdd]
  · rw [memory]
    exact record_word (work_valid c) (byteView s.mem) slots (coordinateSlot second) _ number bound

theorem take_store {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) (second : Bool)
    (site : s.rip = base + BitVec.ofNat 64 (storeOffset second)) {known : SlotValues} {value : Nat}
    (slots : (workAt c.cpu).Holds (byteView s.mem) known) (number : (limbs s).value = value) (bound : value < prime) :
    let out := execute (storeAt second) s
    ∃ events, LinkedReplay (family base) c.authority s events out ∧ Engine c out ∧
      out.rip = base + (if second then 216#64 else 130#64) ∧
      (workAt c.cpu).Holds (byteView out.mem) (setSlot known (coordinateSlot second) value) :=
  ⟨_, take_store_observed engine second site slots number bound⟩

def parsedSlots (c : Invocation base) : SlotValues :=
  setSlot
    (setSlot initialSlots .localX (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false))
    .localY (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true)

theorem parse_accepted {base : Val} (c : Invocation base)
    (tag : c.cpu.mem.read (inputAt c.cpu).base = 4#8)
    (xBound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false < prime)
    (yBound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true < prime) :
    ∃ events out, LinkedReplay (family base) c.authority c.cpu events out ∧ out.rip = base + 216#64 ∧
      Engine c out ∧ (workAt c.cpu).Holds (byteView out.mem) (parsedSlots c) := by
  obtain ⟨prologue, first, engine, pc⟩ := started c
  rw [if_pos tag] at pc
  obtain ⟨xCheck, readX, engineX, posX, valX, _, _⟩ := take_check first engine false pc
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

theorem parse_rejected {base : Val} (c : Invocation base)
    (tag : c.cpu.mem.read (inputAt c.cpu).base = 4#8)
    (outside : ¬coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false < prime ∨
      ¬coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true < prime) :
    ∃ events body out, LinkedReplay (family base) c.authority c.cpu events out ∧
      Returned c.cpu body out ∧ out.regs.get .rax = 5#64 := by
  obtain ⟨prologue, first, engine, pc⟩ := started c
  rw [if_pos tag] at pc
  obtain ⟨xCheck, readX, engineX, posX, valX, statusX, _⟩ := take_check first engine false pc
  by_cases xBound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false < prime
  · have yOutside := outside.resolve_left (fun invalid => invalid xBound)
    rw [if_pos xBound] at posX
    obtain ⟨xStore, setX, afterX, nextX, _⟩ := take_store engineX false posX (initial_holds _ _) valX xBound
    have beforeY := (first.append readX).append setX
    obtain ⟨yCheck, readY, engineY, posY, _, statusY, _⟩ := take_check beforeY afterX true nextX
    rw [if_neg yOutside] at posY
    have throughY := beforeY.append readY
    obtain ⟨back, finish, returned⟩ := leave_linked throughY engineY posY
    exact ⟨_, _, _, throughY.append finish, returned, returned.status.trans statusY⟩
  · rw [if_neg xBound] at posX
    have throughX := first.append readX
    obtain ⟨back, finish, returned⟩ := leave_linked throughX engineX posX
    exact ⟨_, _, _, throughX.append finish, returned, returned.status.trans statusX⟩

end Crypto.P256.PointLoad.X86_64
