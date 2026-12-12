import Proofs.KzgValidateG1.ARMAdmission

set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes readMemoryBytes read_word_bytes setupEvents)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)

def scanInput (s : State) := readMemoryBytes s.mem (input s).base

theorem scanInput_eq (s : State) : scanInput s = inputBytes s := (read_word_bytes _ _).symm

def frontTrace (base sp source : Address) (yes : Bool) : List InstructionObservation :=
  captureEvents base sp ++ scanEvents (base + 36#64) (sp - 96#64) source ++
    [⟨base + 112#64, base + (if yes then 116#64 else 236#64), sp - 96#64, sp - 96#64, []⟩]

structure Front (base : Address) (s t : State) where
  infinity : Bool
  isInfinity : infinity = true ↔ KzgValidateG1.isInfinity (inputBytes s)
  run : LinkedExecution (imageAt base) s (frontTrace base s.sp (input s).base infinity) t
  pc : t.pc = base + (if infinity then 116#64 else 236#64)
  stack : t.sp = s.sp - 96#64
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  live : t.status = .Running
  frame : ∀ p, ¬ (saved s).Contains p → t.mem.cells p = s.mem.cells p

theorem front {base : Address} {s : State} (r : Resources base s) :
    ∃ t, Nonempty (Front base s t) := by
  have valid := stack_valid r.stackSpace
  have fits : 2640 + 96 ≤ 2736 := by decide
  have saveValid : (saved s).Valid := regionSlice_valid _ _ _ valid fits
  have write (i : Fin 12) :
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_address]
    exact caller_region_write _ _ saveValid
      (fun p h => r.stackWrite p (regionSlice_inside _ _ _ valid fits p h)) _ _
      (by have bounded := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have aligned := BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp r.parser.alignedStack) (by decide)
  let a := runDecoded capture s
  have cap := capture_effect s r.parser.alignedStack aligned write
  have capRun := segment fragments.1 (show s.pc = base + BitVec.ofNat 64 0 from by simpa using r.pc)
    r.outerImage (cap.live.trans r.live)
  have capturedFrame (p : Address) (outside : ¬(saved s).Contains p) :
      a.mem.cells p = s.mem.cells p := by
    have no := caller_outside_delta _ saveValid p outside
    rw [saved_address] at no
    rw [cap.memory]
    exact writeWords_outside _ _ _ 12 _ no
  have scanRead (off n : Nat) (bound : off + n ≤ 48) :
      a.mem.canRead (a.readReg64 .x19 + BitVec.ofNat 64 off) n = true := by
    rw [cap.input]
    exact keeps_read capRun _ _ (caller_region_read _ _ r.parser.inputValid r.parser.inputRead off n bound)
  have head : a.mem.canRead (a.readReg64 .x19) 1 = true := by simpa using scanRead 0 1 (by decide)
  have scanReads : BlsG1Uncompress.ARM64.ScanReads a.mem (a.readReg64 .x19) :=
    ⟨scanRead 1 1 (by decide), scanRead 2 2 (by decide), scanRead 4 4 (by decide),
      scanRead 8 8 (by decide), scanRead 16 8 (by decide), scanRead 24 8 (by decide),
      scanRead 32 8 (by decide), scanRead 40 8 (by decide)⟩
  let b := runDecoded scan a
  have scanned := scan_effect a head scanReads
  have here : a.pc = base + 36#64 := cap.pc.trans (congrArg (· + 36#64) r.pc)
  have scanRun := segment fragments.2.1 here (capRun.keeps_code r.outerImage) (scanned.live.trans (cap.live.trans r.live))
  have bpc : b.pc = base + 112#64 := by rw [scanned.pc, here, BitVec.add_assoc]; rfl
  let yes := b.readReg64 .x9 == 0
  let t := execute dispatch b
  have routed := dispatch_replay bpc (scanRun.keeps_code (capRun.keeps_code r.outerImage))
    (scanned.live.trans (cap.live.trans r.live))
  have preserved : readMemoryBytes a.mem (a.readReg64 .x19) = scanInput s := by
    unfold scanInput
    rw [cap.input]
    apply Vector.ext
    intro i inside
    have hit : (input s).Contains ((input s).base + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ r.parser.inputValid i inside
    have apart : ¬(saved s).Contains ((input s).base + BitVec.ofNat 64 i) := by
      intro held
      exact r.stackSeparate _ (regionSlice_inside _ _ _ valid fits _ held) (.inr (.inl hit))
    simp only [readMemoryBytes, Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (capturedFrame _ apart))
  have selected : yes = true ↔ KzgValidateG1.isInfinity (inputBytes s) := by
    change (b.readReg64 .x9 == 0) = true ↔ _
    rw [beq_iff_eq, scanned.value]
    change scanValue a = 0 ↔ _
    rw [scan_value_zero, preserved, scanInput_eq]
  have tpc : t.pc = base + (if yes then 116#64 else 236#64) := by
    change (execute dispatch b).pc = _
    rw [dispatch_effect]
    by_cases zero : b.readReg64 .x9 = 0
    · rw [if_pos zero]
      simp [yes, zero, State.advancePC, bpc, BitVec.add_assoc]
    · rw [if_neg zero]
      have zero' : b.readReg64 .x9 ≠ 0#64 := zero
      simp [yes, zero', State.setPC, bpc, BitVec.add_assoc]
  have tregs : t.regs = b.regs ∧ t.sp = b.sp ∧ t.mem = b.mem ∧ t.status = b.status := by
    change (execute dispatch b).regs = _ ∧ (execute dispatch b).sp = _ ∧
      (execute dispatch b).mem = _ ∧ (execute dispatch b).status = _
    rw [dispatch_effect]
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have ecap : Crypto.HMACSHA256.ARM64.decodedEvents capture s = captureEvents base s.sp := by
    rw [cap.observed, r.pc]
  have escan : Crypto.HMACSHA256.ARM64.decodedEvents scan a =
      scanEvents (base + 36#64) (s.sp - 96#64) (input s).base := by
    rw [scan_observations a head scanReads, here, cap.stack, cap.input]
    rfl
  have eroute : route b yes =
      ⟨base + 112#64, base + (if yes then 116#64 else 236#64), s.sp - 96#64, s.sp - 96#64, []⟩ := by
    rw [← dispatch_observations b]
    change (⟨b.pc, t.pc, b.sp, t.sp, []⟩ : InstructionObservation) = _
    rw [bpc, tpc, tregs.2.1, scanned.sp, cap.stack]
  have body := (capRun.append scanRun).append routed
  rw [ecap, escan, show (b.readReg64 .x9 == 0) = yes from rfl, eroute] at body
  have readReg (reg : Arm64.Reg) : t.readReg64 reg = b.readReg64 reg := by
    cases reg <;> simp [State.readReg64, tregs.1, tregs.2.1]
  exact ⟨t, ⟨⟨yes, selected, body, tpc, tregs.2.1.trans (scanned.sp.trans cap.stack),
    (readReg .x19).trans (scanned.input.trans cap.input),
    (readReg .x20).trans (scanned.output.trans cap.output),
    tregs.2.2.1.trans (scanned.memory.trans cap.memory),
    tregs.2.2.2.trans (scanned.live.trans (cap.live.trans r.live)),
    fun p outside => by rw [tregs.2.2.1, scanned.memory]; exact capturedFrame p outside⟩⟩⟩

theorem call_point {base : Address} {s t : State} (r : Resources base s) (f : Front base s t)
    (delegate : f.infinity = false) :
    ∃ c, Launched base s c ∧
      LinkedExecution (imageAt base) s (frontTrace base s.sp (input s).base false ++
        setupEvents (s.sp - 96#64) (base + 236#64) 2 ++
        [⟨base + 244#64, pointBase base, s.sp - 96#64, s.sp - 96#64, []⟩]) c := by
  let a := runDecoded pointArgs t
  let c := execute pointCall a
  have args := prepare_args t
  have offset : t.pc = base + 236#64 := by simpa only [delegate, Bool.false_eq_true, if_false] using f.pc
  have ready : a.pc = base + 244#64 := by rw [args.pc, offset, BitVec.add_assoc]; rfl
  have aRun := segment fragments.2.2.2.2.2.1 offset (f.run.keeps_code r.outerImage) (args.live.trans f.live)
  have effect : c = (a.writeReg64 .lr (a.pc + 4#64)).setPC (a.pc + BitVec.ofInt 64 (Image.arm64PointDelta - 244)) := by
    rw [show c = execute pointCall a from rfl, pointCall, call_state]
  have alive : c.status = .Running := by rw [effect]; exact args.live.trans f.live
  have call := branch fragments.2.2.2.2.2.2.1 (.call _) ready (by decide)
    (aRun.keeps_code (f.run.keeps_code r.outerImage)) (args.live.trans f.live) alive
  have atPoint : c.pc = pointBase base := by
    rw [effect]
    change a.pc + _ = _
    rw [ready, pointBase, BitVec.add_assoc]
    rfl
  have link : c.readReg64 .lr = base + 248#64 := by
    rw [effect]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.write,
      Arm64.RegFile.read, State.setPC, ready, BitVec.add_assoc]
  have st : c.sp = s.sp - 96#64 := args.stack.trans f.stack
  have src : c.readReg64 .x0 = s.readReg64 .x0 := args.input.trans f.input
  have dst : c.readReg64 .x1 = s.readReg64 .x1 := args.output.trans f.output
  have memory : c.mem = frameMem s 96#64 := args.memory.trans f.memory
  have traceArgs : Crypto.HMACSHA256.ARM64.decodedEvents pointArgs t =
      setupEvents (s.sp - 96#64) (base + 236#64) 2 := by rw [args.observed, argsEvents, f.stack, offset]
  have traceCall : instructionObservation pointCall a =
      ⟨base + 244#64, pointBase base, s.sp - 96#64, s.sp - 96#64, []⟩ := by
    change (⟨a.pc, c.pc, a.sp, c.sp, []⟩ : InstructionObservation) = _
    rw [ready, atPoint, st, args.stack, f.stack]
  have full := (f.run.append aRun).append call
  rw [delegate, traceArgs, traceCall] at full
  refine ⟨c, ⟨⟨_, full⟩, atPoint, link, st, src, dst, memory, alive, ?_⟩, full⟩
  intro p outside
  rw [memory, ← f.memory]
  exact f.frame p outside

end Crypto.KzgValidateG1.ARM64
