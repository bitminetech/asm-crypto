import Proofs.KzgRootsOfUnity.ARMShiftPath

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted run_append)
open Crypto.Kzg.FrPow (limb limbAt ExponentWords)
open Crypto.P256.ModAdd.ARM64 (wordAt writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_word decodedEvents decodedEvents_length)

def exponentAddress (base : Word) : Word := base + BitVec.ofNat 64 arm64ExponentOffset

structure PreludeGrants (base : Word) (s : State) : Prop where
  readable : ∀ i : Fin 4, s.mem.canRead (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  literal : ∀ i : Fin 4, s.mem.readSized .X64 false (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) =
    limb modulusMinusOne i
  writable : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  aligned : s.spAligned = true

def generatorArgs (s : State) : State :=
  ((s.writeReg64 .x0 (s.sp + 32#64)).writeReg64 .x1 7#64).setPC (s.pc + 8#64)

theorem prepare_generator_effect (s : State) : runDecoded prepareGenerator s = generatorArgs s := by
  simp [prepareGenerator, generatorArgs, runDecoded, Crypto.X25519.Mul.ARM64.movz, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.advancePC, State.setPC,
    State.writeReg64, State.writeReg, State.readReg, BitVec.add_assoc]

def exponentPrepared (s : State) : State :=
  let shifted := afterExponentShift (afterExponentLoad (afterOrder s))
  (shifted.setMem (writeLimbs shifted.mem shifted.sp (shiftedWords shifted))).setPC (shifted.pc + 8#64)

theorem load_canonical {base : Word} {s : State} (pc : s.pc = base + 0x38#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : (afterExponentLoad s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents exponentLoad s) (afterExponentLoad s) := by
  obtain ⟨events, replay⟩ := fragment_replay fragment_starts.2.1 pc loaded live
  rw [replay.decoded_events] at replay
  exact replay_linked (routine := Code.roots) replay (checkStraightLine_permitted fragment_starts.2.1)

theorem prepare_generator_canonical {base : Word} {s : State}
    (pc : s.pc = base + 0x6c#64) (loaded : (imageAt base .roots).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := generatorArgs ((s.setMem (writeLimbs s.mem s.sp (shiftedWords s))).setPC (s.pc + 8#64))
    LinkedExecution (imageAt base) s (decodedEvents (writeExponent ++ prepareGenerator) s) out := by
  dsimp only
  have result : runDecoded (writeExponent ++ prepareGenerator) s =
      generatorArgs ((s.setMem (writeLimbs s.mem s.sp (shiftedWords s))).setPC (s.pc + 8#64)) := by
    rw [run_append, exponent_write s aligned write, prepare_generator_effect]
  have awake : (runDecoded (writeExponent ++ prepareGenerator) s).status = .Running := by
    rw [result]
    exact live
  obtain ⟨events, replay⟩ := fragment_replay fragment_starts.2.2.1 pc loaded awake
  rw [replay.decoded_events, result] at replay
  exact replay_linked (routine := Code.roots) replay (checkStraightLine_permitted fragment_starts.2.2.1)

theorem generator_arg (s : State) : (generatorArgs s).readReg64 .x0 = s.sp + 32#64 := by
  simp [generatorArgs, State.writeReg64, State.readReg64, State.readReg, State.writeReg,
    State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1]

theorem generator_seven (s : State) : (generatorArgs s).readReg64 .x1 = 7#64 := by
  simp [generatorArgs, State.writeReg64, State.readReg64, State.readReg, State.writeReg,
    State.setPC, RegFile.read, RegFile.write, Reg.x1]

def preludePrefixTrace (s : State) : List InstructionObservation :=
  (decodedEvents orderCode s ++ decodedEvents exponentLoad (afterOrder s)) ++
    decodedEvents exponentShift (afterExponentLoad (afterOrder s))

def preludeTrace (s : State) : List InstructionObservation :=
  preludePrefixTrace s ++
    decodedEvents (writeExponent ++ prepareGenerator) (afterExponentShift (afterExponentLoad (afterOrder s)))

structure PreludeResult (base : Word) (s out : State) (k : Nat) : Prop where
  path : ∃ events, events.length = 21 ∧ LinkedExecution (imageAt base) s events out
  canonical : LinkedExecution (imageAt base) s (preludeTrace s) out
  pc : out.pc = base + 0x7c#64
  stack : out.sp = s.sp
  live : out.status = .Running
  arg : out.readReg64 .x0 = s.sp + 32#64
  seven : out.readReg64 .x1 = 7#64
  registers : RegisterFrame nativeSaved s out
  memory : ∃ w : Crypto.P256.ModAdd.Words, out.mem = writeLimbs s.mem s.sp w
  word : ∀ i : Fin 4, out.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (exponent (2 ^ k))).word i

private theorem complete_prelude {base : Word} {s c : State} {k : Nat}
    (point : c = afterExponentShift (afterExponentLoad (afterOrder s)))
    (path : LinkedExecution (imageAt base) s (preludePrefixTrace s) c) (loaded : (imageAt base .roots).CodeLoaded c.mem)
    (cpc : c.pc = base + 0x6c#64) (csp : c.sp = s.sp) (cMem : c.mem = s.mem) (cLive : c.status = .Running)
    (cRegs : RegisterFrame nativeSaved s c) (cAlign : c.spAligned = true)
    (cWrite : ∀ i : Fin 4, c.mem.canWrite (c.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (read_word : ∀ i : Fin 4, limbAt (shiftedWords c) i = (ExponentWords.ofNat (exponent (2 ^ k))).word i) :
    ∃ out, PreludeResult base s out k := by
  have argPath := prepare_generator_canonical cpc loaded cLive cAlign cWrite
  have canonical : LinkedExecution (imageAt base) s (preludeTrace s)
      (generatorArgs ((c.setMem (writeLimbs c.mem c.sp (shiftedWords c))).setPC (c.pc + 8#64))) := by
    unfold preludeTrace
    rw [← point]
    exact path.append argPath
  let stored := (c.setMem (writeLimbs c.mem c.sp (shiftedWords c))).setPC (c.pc + 8#64)
  refine ⟨generatorArgs stored, ⟨preludeTrace s, ?_, canonical⟩, canonical, ?_, csp, cLive, ?_,
    generator_seven _, ?_, ?_, ?_⟩
  · simp only [preludeTrace, preludePrefixTrace, List.length_append, decodedEvents_length]
    rfl
  · change c.pc + 8#64 + 8#64 = _
    rw [cpc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [generator_arg]
    change c.sp + 32#64 = _
    rw [csp]
  · have frame := decoded_register_frame nativeSaved (writeExponent ++ prepareGenerator) c (by decide +kernel)
    rw [run_append, exponent_write c cAlign cWrite, prepare_generator_effect] at frame
    exact cRegs.trans frame
  · refine ⟨shiftedWords c, ?_⟩
    change writeLimbs c.mem c.sp (shiftedWords c) = _
    rw [cMem, csp]
  · intro i
    change (writeLimbs c.mem c.sp (shiftedWords c)).read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) = _
    rw [← csp, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have indexing : wordAt (shiftedWords c) i = limbAt (shiftedWords c) i := by
      have fit := i.isLt
      generalize i.val = j at *
      interval_cases j <;> rfl
    exact indexing.trans (read_word i)

set_option maxHeartbeats 1500000 in
theorem prepare_exponent {base : Word} {s : State} {k : Nat} (one : 1 ≤ k) (small : k ≤ 32)
    (order : s.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k)) (pc : s.pc = base + 0x28#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running)
    (grants : PreludeGrants base s) :
    ∃ out, PreludeResult base s out k := by
  let a := afterOrder s
  let b := afterExponentLoad a
  let c := afterExponentShift b
  obtain ⟨right, left, afterPc, afterMem, afterSp, afterLive⟩ := order_count k one small s order
  have orderPath := order_canonical pc loaded live
  have apc : a.pc = base + 0x38#64 := by rw [afterPc, pc, BitVec.add_assoc]; rfl
  have address : a.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x38) = exponentAddress base := by
    rw [apc, BitVec.add_assoc]
    rfl
  obtain ⟨read0, read1, read2, read3, count, negCount, loadPc, loadSp, loadMem, loadLive⟩ :=
    exponent_load a (exponentAddress base) address
      (by simpa [a, afterMem] using grants.readable 0) (by simpa [a, afterMem] using grants.readable 1)
      (by simpa [a, afterMem] using grants.readable 2) (by simpa [a, afterMem] using grants.readable 3)
  have bpc : b.pc = base + 0x44#64 := by rw [loadPc, apc, BitVec.add_assoc]; rfl
  have alive : b.status = .Running := loadLive.trans (afterLive.trans live)
  have loadPath := load_canonical apc (orderPath.keeps_code loaded) alive
  have shiftPath :=
    exponent_shift_canonical bpc (loadPath.keeps_code (orderPath.keeps_code loaded)) alive
  have right' : b.readReg64 .x9 = BitVec.ofNat 64 k := count.trans right
  have left' : b.readReg64 .x10 = -(BitVec.ofNat 64 k) := negCount.trans left
  obtain ⟨_, _, _, _, shiftPc, shiftSp, shiftMem, shiftLive⟩ := exponent_shift_words b k one small right' left'
  have cpc : c.pc = base + 0x6c#64 := by rw [shiftPc, bpc, BitVec.add_assoc]; rfl
  have csp : c.sp = s.sp := shiftSp.trans (loadSp.trans afterSp)
  have cMem : c.mem = s.mem := shiftMem.trans (loadMem.trans afterMem)
  have cLive : c.status = .Running := shiftLive.trans alive
  have cAlign : c.spAligned = true := by simpa only [State.spAligned, csp] using grants.aligned
  have cWrite (i : Fin 4) : c.mem.canWrite (c.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [csp, cMem]
    exact grants.writable i
  have throughShift := (orderPath.append loadPath).append shiftPath
  have read_word (i : Fin 4) :
      (shiftedWords c |> fun w => limbAt w i) = (ExponentWords.ofNat (exponent (2 ^ k))).word i := by
    apply exponent_limbs b k one small right' left' _ _ _ _ i i.isLt
    · exact read0.trans (by simpa [a, afterMem] using grants.literal 0)
    · exact read1.trans (by simpa [a, afterMem] using grants.literal 1)
    · exact read2.trans (by simpa [a, afterMem] using grants.literal 2)
    · exact read3.trans (by simpa [a, afterMem] using grants.literal 3)
  have countRegs : RegisterFrame nativeSaved s a :=
    decoded_register_frame nativeSaved orderCode s (by decide +kernel)
  have loadRegs : RegisterFrame nativeSaved a b :=
    decoded_register_frame nativeSaved exponentLoad a (by decide +kernel)
  have shiftedRegs : RegisterFrame nativeSaved b c := exponent_shift_frame b
  exact complete_prelude rfl throughShift
    (throughShift.keeps_code loaded) cpc csp cMem cLive
    ((countRegs.trans loadRegs).trans shiftedRegs) cAlign cWrite read_word

end Crypto.Kzg.RootsOfUnity.ARM64
