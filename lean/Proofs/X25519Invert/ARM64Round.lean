import Proofs.X25519Invert.ARM64RoundTrace
import Proofs.X25519Invert.ARM64PublicCall

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

def afterSquare (s : Arm64.State) : Arm64.State :=
  runDecoded exponentTest (productCall .square s)

def afterProducts (s : Arm64.State) (i : Fin 255) : Arm64.State :=
  if exponent.testBit i.val then execute (.b 20) (productCall .multiply (afterSquare s))
  else runDecoded retainSquare (afterSquare s)

def runRound (s : Arm64.State) (i : Fin 255) : Arm64.State :=
  runDecoded advanceRound (afterProducts s i)

theorem LinkedReplay.final_running {base : BitVec 64} {s t : Arm64.State}
    {events : List InstructionObservation} (path : LinkedReplay base s events t) :
    t.status = .Running := by
  induction path with
  | nil _ live => exact live
  | step _ _ _ _ _ ih => exact ih

theorem table_counter (s : Arm64.State) {index : Nat} (range : index < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (read : s.mem.canRead (tableAddress s index) 8 = true)
    (word : s.mem.read64 (tableAddress s index) = exponentWord (index / 64)) :
    (runDecoded exponentTest s).readReg64 .x20 = BitVec.ofNat 64 index := by
  have previous := (table_prefix_effect s range counter read word).1
  let ready := runDecoded beforeExponentBranch s
  change (Crypto.ChaCha20.ARM64.execute skipProduct
    (Crypto.ChaCha20.ARM64.execute variableShift ready)).readReg64 .x20 = _
  rw [skip_effect]
  split
  · rw [reg_advance, shift_effect, reg_advance]
    exact previous
  · rw [reg_set_pc, shift_effect, reg_advance]
    exact previous

structure RoundResources (s : Arm64.State) (i : Fin 255) : Prop where
  square : MultiplyResources (CallSite.square.callee s)
  tableRead : (productCall .square s).mem.canRead (tableAddress (productCall .square s) i.val) 8 = true
  tableWord : (productCall .square s).mem.read64 (tableAddress (productCall .square s) i.val) =
    exponentWord (i.val / 64)
  retain : exponent.testBit i.val = false → RetainAccess (afterSquare s)
  multiply : exponent.testBit i.val = true → MultiplyResources (CallSite.multiply.callee (afterSquare s))

def productEvents (s : Arm64.State) (i : Fin 255) : List InstructionObservation :=
  (CallSite.square.events s ++ decodedEvents exponentTest (productCall .square s)) ++
    if exponent.testBit i.val then CallSite.multiply.events (afterSquare s) ++
      [instructionObservation (.b 20) (productCall .multiply (afterSquare s))]
    else decodedEvents retainSquare (afterSquare s)

def roundEvents (s : Arm64.State) (i : Fin 255) : List InstructionObservation :=
  productEvents s i ++ decodedEvents advanceRound (afterProducts s i)

theorem product_trace {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    LinkedReplay base s (productEvents s i) (afterProducts s i) ∧
      (afterProducts s i).pc = base + 0x80#64 ∧
      (afterProducts s i).readReg64 .x20 = BitVec.ofNat 64 i.val := by
  have square := (CallSite.square.events_path pc loaded mulLoaded live resources.square).1
  obtain ⟨_, _, _, squarePC, _, _, squareCounter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live resources.square
  have tablePC : (productCall .square s).pc = base + 0x48#64 := by
    change (productCall .square s).pc = _
    rw [show (productCall .square s).pc = _ from squarePC, BitVec.add_assoc]
    rfl
  obtain ⟨table, branch⟩ := table_trace _ i.isLt tablePC
    (squareCounter.trans counter) (square.keeps_code loaded) square.final_running
    resources.tableRead resources.tableWord
  have previous := square.append table
  have index := table_counter _ i.isLt (squareCounter.trans counter) resources.tableRead resources.tableWord
  cases bit : exponent.testBit i.val
  · have copiedPC : (afterSquare s).pc = base + 0x70#64 := by
      simpa only [bit, Bool.false_eq_true, if_false] using branch
    have access := resources.retain bit
    have copy := retain_trace (afterSquare s) copiedPC (previous.keeps_code loaded)
      previous.final_running access
    have effect := retain_effect (afterSquare s) access
    have atLatch : (runDecoded retainSquare (afterSquare s)).pc = base + 0x80#64 := by
      rw [effect.2.2.1, copiedPC, BitVec.add_assoc]
      rfl
    exact ⟨by simpa only [afterProducts, productEvents, bit, Bool.false_eq_true, if_false] using
        previous.append copy,
      by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using atLatch,
      by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using effect.2.2.2.2.trans index⟩
  · have taken : (afterSquare s).pc = base + 0x5c#64 := by
      simpa only [bit, if_true] using branch
    obtain ⟨_, _, _, ret, _, _, kept⟩ :=
      CallSite.multiply.runMultiply taken (previous.keeps_code loaded)
        (previous.keeps_code mulLoaded) previous.final_running (resources.multiply bit)
    have extra := (CallSite.multiply.events_path taken (previous.keeps_code loaded)
      (previous.keeps_code mulLoaded) previous.final_running (resources.multiply bit)).1
    have jumpPC : (productCall .multiply (afterSquare s)).pc = base + 0x6c#64 := by
      rw [show (productCall .multiply (afterSquare s)).pc = _ from ret, BitVec.add_assoc]
      rfl
    have beforeJump := previous.append extra
    have jump := skip_square_trace (productCall .multiply (afterSquare s)) jumpPC
      (beforeJump.keeps_code loaded) beforeJump.final_running
    have atLatch : (execute (.b 20) (productCall .multiply (afterSquare s))).pc = base + 0x80#64 := by
      change (productCall .multiply (afterSquare s)).pc + 20#64 = _
      rw [jumpPC, BitVec.add_assoc]
      rfl
    have finalCounter : (execute (.b 20) (productCall .multiply (afterSquare s))).readReg64 .x20 =
        BitVec.ofNat 64 i.val := by
      rw [show execute (.b 20) (productCall .multiply (afterSquare s)) =
        (productCall .multiply (afterSquare s)).setPC
          ((productCall .multiply (afterSquare s)).pc + 20#64) from rfl, reg_set_pc]
      exact kept.trans index
    exact ⟨by simpa only [afterProducts, productEvents, bit, if_true, List.append_assoc] using
        beforeJump.append jump,
      by simpa only [afterProducts, bit, if_true] using atLatch,
      by simpa only [afterProducts, bit, if_true] using finalCounter⟩

theorem round_trace {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    LinkedReplay base s (roundEvents s i) (runRound s i) ∧
      (runRound s i).pc = (if 0 < i.val then base + 0x38#64 else base + 0x88#64) ∧
      (runRound s i).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64 := by
  have products := product_trace s i pc counter loaded mulLoaded live resources
  obtain ⟨path, atLatch, latchCounter⟩ := products
  obtain ⟨latch, exitPC, finalCounter, _⟩ := latch_trace _ i atLatch latchCounter
    (path.keeps_code loaded) path.final_running
  exact ⟨path.append latch, exitPC, finalCounter.trans (congrArg (· - 1#64) latchCounter)⟩

theorem round_replay {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    (∃ events, LinkedReplay base s events (runRound s i)) ∧
      (runRound s i).pc = (if 0 < i.val then base + 0x38#64 else base + 0x88#64) ∧
      (runRound s i).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64 := by
  obtain ⟨trace, exit, index⟩ := round_trace s i pc counter loaded mulLoaded live resources
  exact ⟨⟨_, trace⟩, exit, index⟩

theorem final_round_status {base : BitVec 64} (s : Arm64.State)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = 0#64)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (res : RoundResources s ⟨0, by decide⟩) :
    (runRound s ⟨0, by decide⟩).readReg64 .x0 = 0#64 := by
  have bit : exponent.testBit 0 = true := by decide +kernel
  obtain ⟨⟨_, square⟩, _, _, squareRet, _, _, sqCounter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live res.square
  have atTable : (productCall .square s).pc = base + 0x48#64 := by
    rw [show (productCall .square s).pc = _ from squareRet, BitVec.add_assoc]
    rfl
  obtain ⟨⟨_, table⟩, branch⟩ := table_replay _ (by decide : 0 < 255) atTable
    (sqCounter.trans counter) (square.keeps_code loaded) square.final_running res.tableRead res.tableWord
  have atCall : (afterSquare s).pc = base + 0x5c#64 := by simpa only [bit, if_true] using branch
  have before := square.append table
  obtain ⟨_, effect, _, _, _, _, _⟩ := CallSite.multiply.runMultiply atCall
    (before.keeps_code loaded) (before.keeps_code mulLoaded) before.final_running (res.multiply bit)
  have frame := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0) advanceRound
    (afterProducts s ⟨0, by decide⟩) (by decide +kernel)
  have kept := frame.regs 0#5 (by decide)
  change (runDecoded advanceRound (afterProducts s ⟨0, by decide⟩)).readReg64 .x0 = _
  rw [show (runDecoded advanceRound (afterProducts s ⟨0, by decide⟩)).readReg64 .x0 = _ from kept]
  simp only [afterProducts, bit, if_true]
  rw [show execute (.b 20) (productCall .multiply (afterSquare s)) =
    (productCall .multiply (afterSquare s)).setPC ((productCall .multiply (afterSquare s)).pc + 20) from rfl,
    reg_set_pc]
  exact effect.success

end Crypto.X25519.Invert.ARM64
