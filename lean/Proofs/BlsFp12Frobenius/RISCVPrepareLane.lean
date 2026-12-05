import Proofs.BlsFp12Frobenius.RISCVCopyStage
import Proofs.BlsFp12Frobenius.RISCVNegStage
import Proofs.BlsFp12Frobenius.RISCVPlatform

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Neg (readFp2 fp2Region fp2_bytes_agree)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside words_agree)
open Crypto.BlsFpNeg (negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp2Add.ARM64 (original_words lowOutside words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

structure ReadyLane (base : Addr) (initial current : CPU) (i : Fin 6) : Prop where
  pointers : Pointers base initial current i.val
  pc : current.pc = base + 42#64
  prefixValues : Prefix (input initial) (output initial) (stack initial) initial.mem current.mem i.val

def indexed (s : CPU) := run addresses s
def copyBegin (s : CPU) := run copySetup (indexed s)
def copyDone (s : CPU) := runCopy (copyBegin s) 6
def negationArgs (s : CPU) := run readyNegate (copyDone s)
def negationCall (s : CPU) := run [callNegate] (negationArgs s)

structure ScratchLane (base : Addr) (initial before current : CPU) (i : Fin 6) : Prop where
  pointers : Pointers base initial current i.val
  pc : current.pc = base + 102#64
  offset : current.reg 21#5 = BitVec.ofNat 64 (96 * (i : Nat))
  degree : current.reg 22#5 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  value : readFp2 current.mem (scratch initial) =
    ⟨(readFp2 before.mem (laneAddr (input initial) i)).c0, negateWords (readFp2 before.mem (laneAddr (input initial) i)).c1⟩
  original : (readFp2 before.mem (laneAddr (input initial) i)).canonical
  frame : ∀ p, ¬ (temporary initial).Contains p → current.mem.cells p = before.mem.cells p
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → current.reg r = before.reg r

def PrepareTrace {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 6) (events : List (List Observation)) : Prop :=
  ∃ a b d, BlsFpNeg.RISCV64.Path (negateSite base) (negationCall s) a b d ∧
    NegateReady base c.cpu (negationCall s) i ∧ Addressed base c.cpu s (indexed s) i ∧
    events = ((((observations addresses s ++ observations copySetup (indexed s)) ++ copyTrace (copyBegin s) 6) ++
      observations readyNegate (copyDone s)) ++ observations [callNegate] (negationArgs s)) ++ nativeEvents ((a ++ b) ++ d)

attribute [local irreducible] run runCopy

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
theorem prepare_lane {base : Addr} (c : Invocation base) {s : CPU} {earlier}
    (prior : Path base c.cpu earlier s) (i : Fin 6) (ready : ReadyLane base c.cpu s i) :
    ∃ out events, Path base s events out ∧ ScratchLane base c.cpu s out i ∧ PrepareTrace c s i events := by
  let lane := laneAddr (input c.cpu) i
  let located := indexed s
  let started := copyBegin s
  let written := copyDone s
  let args := negationArgs s
  let called := negationCall s
  have locate := addressing i ready.pointers ready.pc (prior.index c i)
  have address := local_fragment c prior fragments_checked.2.1 ready.pc
    (address_grants c i ready.pointers ready.pc prior)
  have setup := copy_setup i locate
  have toCopy := local_fragment c (prior.append address) fragments_checked.2.2.1 locate.pc (pure_grants located).1
  obtain ⟨copies, copy⟩ := copy_stage c ((prior.append address).append toCopy) i setup.1 setup.2.2.1
    setup.2.2.2.1 setup.2.2.2.2.1 6 (by decide)
  have preCopies := (address.append toCopy).append copies
  have atWrite : written.pc = base + 92#64 := by
    have copyPC : written.pc = (if (6 : Nat) = 6 then started.pc + 18#64 else started.pc) := copy.pc
    have startPC : started.pc = base + 74#64 := setup.1
    rw [copyPC, if_pos rfl, startPC, BitVec.add_assoc]
    rfl
  have work : Pointers base c.cpu written i.val :=
    ⟨copy.dstSaved.trans setup.2.2.2.2.2.1.result, copy.srcSaved.trans setup.2.2.2.2.2.1.input,
      (copy.loopSaved 19#5 (by decide)).trans setup.2.2.2.2.2.1.table,
      (copy.loopSaved 20#5 (by decide)).trans setup.2.2.2.2.2.1.count, copy.stack.trans setup.2.2.2.2.2.1.work⟩
  have srcReady : written.reg 6#5 = lane := by
    have stayed : started.reg 6#5 = located.reg 6#5 := by
      exact run_keeps_register _ _ _ (by decide +kernel)
    exact (copy.loopSaved 6#5 (by decide)).trans (stayed.trans locate.source)
  have off := (copy.loopSaved 21#5 (by decide)).trans setup.2.2.2.2.2.2.1
  have degreeKnown := (copy.loopSaved 22#5 (by decide)).trans setup.2.2.2.2.2.2.2
  have locatedNeg := negate_arguments i work atWrite srcReady off degreeKnown
  rw [run_append] at locatedNeg
  have beforeJal : args.pc = base + 98#64 := by
    change (run readyNegate written).pc = _
    have shape : (readyNegate.map Op.width).sum = 6 := rfl
    rw [linear_run _ _ (by decide +kernel), shape, atWrite, BitVec.add_assoc]
    rfl
  have prep := local_fragment c (prior.append preCopies) fragments_checked.2.2.2.2.1 atWrite (pure_grants written).2.1
  have call := local_fragment c ((prior.append preCopies).append prep) fragments_checked.2.2.2.2.2.1 beforeJal
    (pure_grants args).2.2.1
  let way := (preCopies.append prep).append call
  let initial := copy_layout c i
  have negMem : called.mem = written.mem := locatedNeg.2.1
  have beforeWrites : written.mem = copyWords started.mem (target started) (source started) 6 := copy.memory
  have setupMem : started.mem = located.mem := setup.2.1
  have setupSrc : source started = lane := setup.2.2.1
  have setupDst : target started = scratch c.cpu := setup.2.2.2.1
  have indexedMem : located.mem = s.mem := locate.mem
  have copyMemory : called.mem = copyWords s.mem (scratch c.cpu) lane 6 := by
    rw [negMem, beforeWrites, setupSrc, setupDst, setupMem, indexedMem]
  have frameCopy (p : Addr) (away : ¬ (temporary c.cpu).Contains p) : called.mem.cells p = s.mem.cells p := by
    rw [copyMemory]
    exact copied_outside _ _ _ _ initial.dst p (fun h => away (initial.temp p h))
  have orig : (readFp2 s.mem lane).canonical := by
    rw [ready.prefixValues.future i (Nat.le_refl _)]
    exact c.reduced i
  have originalInput : readFp2 called.mem lane = readFp2 s.mem lane := by
    apply fp2_bytes_agree _ _ (lane_valid c.inputValid i)
    intro p belongs
    exact frameCopy p (fun h => c.stackInput p ⟨temporary_inside c p h, lane_inside c.inputValid i p belongs⟩)
  have upper : readWords called.mem (lane + 48#64) = (readFp2 s.mem lane).c1 :=
    congrArg BlsFp2Add.Coefficients.c1 originalInput
  have canonical : (readWords called.mem (called.reg 11#5)).value < BlsFpNeg.modulus := by
    have argSrc : called.reg 11#5 = lane + 48#64 := locatedNeg.2.2.2.2.1
    rw [argSrc, upper]
    exact orig.2
  let invocation : NegateReady base c.cpu called i :=
    ⟨locatedNeg.1, locatedNeg.2.2.2.1, locatedNeg.2.2.2.2.1, locatedNeg.2.2.1, locatedNeg.2.2.2.2.2.2.1,
      locatedNeg.2.2.2.2.2.2.2, locatedNeg.2.2.2.2.2.1, canonical⟩
  obtain ⟨out, a, b, d, childRoute, child, result⟩ := negate_stage c (prior.append way) i invocation
  have value : readFp2 out.mem (scratch c.cpu) =
      ⟨(readFp2 s.mem lane).c0, negateWords (readFp2 s.mem lane).c1⟩ := by
    have mem : out.mem = writeWords called.mem (scratch c.cpu + 48#64)
        (negateWords (readWords called.mem (lane + 48#64))) := result.memory
    rw [mem, upper]
    apply congrArg₂ BlsFp2Add.Coefficients.mk
    · apply Eq.trans (original_words _ _ _ _ (lowOutside _))
      rw [copyMemory]
      exact copy_low_words _ _ _
    · apply words_from_read
      intro j
      exact writeWords_word _ _ _ 6 _ j.isLt (by decide)
  have frame (p : Addr) (away : ¬ (temporary c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    have mem : out.mem = writeWords called.mem (scratch c.cpu + 48#64)
        (negateWords (readFp2 called.mem lane).c1) := result.memory
    rw [mem]
    apply Eq.trans _ (frameCopy p away)
    apply writeWords_outside
    have highRegion : copiedRegion (scratch c.cpu + 48#64) 6 = BlsFp12Conjugate.slice (temporary c.cpu) 48 48 := by
      rw [temporary_region]
      rfl
    have fit : (copiedRegion (scratch c.cpu + 48#64) 6).Valid := by
      rw [highRegion]
      exact BlsFp12Conjugate.slice_valid _ _ _ (temporary_valid c) (by change 96 ≤ 96; decide) (by decide)
    apply caller_outside_delta _ fit
    rw [highRegion]
    exact fun hit => away (BlsFp12Conjugate.slice_inside _ _ _ (temporary_valid c) (by change 96 ≤ 96; decide) (by decide) p hit)
  have platform (r : Reg) (h : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
    have steps : called.reg r = written.reg r :=
      ((fragments_keep args r h).2.2.2.2.1).trans ((fragments_keep written r h).2.2.2.1)
    have stored : written.reg r = started.reg r := copy.loopSaved _ (by rcases h with rfl | rfl <;> decide)
    exact (result.registers r h).trans (steps.trans (stored.trans
      (((fragments_keep located r h).2.2.1).trans ((fragments_keep s r h).2.1))))
  exact ⟨out, _, way.append child, ⟨result.pointers, result.pc, result.offset, result.power, value, orig, frame, platform⟩,
    a, b, d, childRoute, invocation, locate, rfl⟩

end Crypto.BlsFp12Frobenius.RISCV64
