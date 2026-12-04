import Proofs.X25519Invert.ARM64RoundTrace
import Proofs.X25519Invert.ARM64PublicCall

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported

open Crypto.HMACSHA256.ARM64 (decodedEvents)

def afterSquare (s : Arm64.State) : Arm64.State :=
  runDecoded exponentTest (productCall .square s)

def afterProducts (s : Arm64.State) (i : Fin 255) : Arm64.State :=
  if exponent.testBit i.val then productCall .multiply (afterSquare s) else afterSquare s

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
  multiply : exponent.testBit i.val = true → MultiplyResources (CallSite.multiply.callee (afterSquare s))

def productEvents (s : Arm64.State) (i : Fin 255) : List InstructionObservation :=
  (CallSite.square.events s ++ decodedEvents exponentTest (productCall .square s)) ++
    if exponent.testBit i.val then CallSite.multiply.events (afterSquare s) else []

def roundEvents (s : Arm64.State) (i : Fin 255) : List InstructionObservation :=
  productEvents s i ++ decodedEvents advanceRound (afterProducts s i)

theorem round_trace {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    LinkedReplay base s (roundEvents s i) (runRound s i) ∧
      (runRound s i).pc = (if 0 < i.val then base + 0x44#64 else base + 0x80#64) ∧
      (runRound s i).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64 := by
  have square := (CallSite.square.events_path pc loaded mulLoaded live resources.square).1
  obtain ⟨_, _, _, squarePC, _, _, squareCounter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live resources.square
  have tablePC : (productCall .square s).pc = base + 0x54#64 := by
    change (productCall .square s).pc = _
    rw [show (productCall .square s).pc = _ from squarePC, BitVec.add_assoc]
    rfl
  obtain ⟨table, branch⟩ := table_trace _ i.isLt tablePC
    (squareCounter.trans counter) (square.keeps_code loaded) square.final_running
    resources.tableRead resources.tableWord
  have previous := square.append table
  have index := table_counter _ i.isLt (squareCounter.trans counter) resources.tableRead resources.tableWord
  have products : LinkedReplay base s (productEvents s i) (afterProducts s i) ∧
      (afterProducts s i).pc = base + 0x78#64 ∧
      (afterProducts s i).readReg64 .x20 = BitVec.ofNat 64 i.val := by
    cases bit : exponent.testBit i.val
    · exact ⟨by simpa only [afterProducts, productEvents, bit, Bool.false_eq_true, if_false, List.append_nil] using previous,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using branch,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using index⟩
    · have taken : (afterSquare s).pc = base + 0x68#64 := by
        simpa only [bit, if_true] using branch
      obtain ⟨_, _, _, ret, _, _, kept⟩ :=
        CallSite.multiply.runMultiply taken (previous.keeps_code loaded)
          (previous.keeps_code mulLoaded) previous.final_running (resources.multiply bit)
      have extra := (CallSite.multiply.events_path taken (previous.keeps_code loaded)
        (previous.keeps_code mulLoaded) previous.final_running (resources.multiply bit)).1
      have atLatch : (productCall .multiply (afterSquare s)).pc = base + 0x78#64 := by
        rw [show (productCall .multiply (afterSquare s)).pc = _ from ret, BitVec.add_assoc]
        rfl
      exact ⟨by simpa only [afterProducts, productEvents, bit, if_true] using previous.append extra,
        by simpa only [afterProducts, bit, if_true] using atLatch,
        by simpa only [afterProducts, bit, if_true] using kept.trans index⟩
  obtain ⟨path, atLatch, latchCounter⟩ := products
  obtain ⟨latch, exitPC, finalCounter, _⟩ := latch_trace _ i atLatch latchCounter
    (path.keeps_code loaded) path.final_running
  exact ⟨path.append latch, exitPC, finalCounter.trans (congrArg (· - 1#64) latchCounter)⟩

theorem round_replay {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) :
    (∃ events, LinkedReplay base s events (runRound s i)) ∧
      (runRound s i).pc = (if 0 < i.val then base + 0x44#64 else base + 0x80#64) ∧
      (runRound s i).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64 := by
  obtain ⟨trace, exit, index⟩ := round_trace s i pc counter loaded mulLoaded live resources
  exact ⟨⟨_, trace⟩, exit, index⟩

end Crypto.X25519.Invert.ARM64
