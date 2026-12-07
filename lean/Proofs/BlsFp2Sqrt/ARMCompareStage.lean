import Proofs.BlsFp2Sqrt.ARMBinaryPublic
import Proofs.BlsFp2Sqrt.ARMCheckLinked
import Proofs.BlsFp2Sqrt.ARMCheckValue

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

inductive Comparison where
  | norm | delta
  deriving DecidableEq

def Comparison.begin : Comparison → Nat | .norm => 124 | .delta => 304
def Comparison.loopOffset (stage : Comparison) := stage.begin + 16
def Comparison.tailOffset (stage : Comparison) := stage.begin + 40
def Comparison.finish (stage : Comparison) := stage.begin + 48
def Comparison.first : Comparison → Fin 4 | .norm => 2 | .delta => 0
def Comparison.flag : Comparison → BitVec 5 | .norm => 21 | .delta => 22

def Comparison.head (stage : Comparison) : List Instr :=
  [addImm .x13 .sp (BitVec.ofNat 12 (48 * stage.first.val)), addImm .x14 .sp 48,
   setZero .x15, initializeCounter]

def Comparison.tail (stage : Comparison) : List Instr :=
  [compareZero .x15, setIfEqual (.gpr stage.flag)]

def Comparison.state (stage : Comparison) (s : State) : State :=
  runDecoded stage.head s

def Comparison.done (stage : Comparison) (s : State) : State :=
  runDecoded (compareLoop 6 ++ stage.tail) (stage.state s)

structure CompareHead (stage : Comparison) (s t : State) : Prop where
  first : t.readReg64 .x13 = s.sp + BitVec.ofNat 64 (48 * stage.first.val)
  second : t.readReg64 .x14 = s.sp + 48#64
  zero : t.readReg64 .x15 = 0#64
  count : t.readReg64 .x16 = 6#64
  memory : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 16#64

theorem compare_head (stage : Comparison) (s : State) (aligned : s.spAligned = true) :
    CompareHead stage s (stage.state s) := by
  cases stage <;> constructor <;>
    simp (config := {decide := true}) [Comparison.state, Comparison.head, Comparison.first, runDecoded,
      addImm, setZero, initializeCounter, execInstWithSvc, execAddSubImm, evalAddSub,
      execMoveWide, addWithCarry64_add, checkRegSPAligned, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
      aligned, BitVec.add_assoc]

theorem compare_sites_exact (stage : Comparison) :
    checkStraightLine wrapperImage stage.begin stage.head = true ∧
    checkStraightLine wrapperImage stage.tailOffset stage.tail = true ∧
    (stage.loopOffset = 140 ∨ stage.loopOffset = 320) := by cases stage <;> decide +kernel

theorem read_words_six (m : Arm64.Memory) (p : Address) (grant : BlsFpSub.ARM64.Reads m p) :
    readableWords m 6 p := by
  change m.canRead p 8 = true ∧ _
  have h := grant 0
  change m.canRead (p + 0#64) 8 = true at h
  rw [BitVec.add_zero] at h
  refine ⟨h, ?_⟩
  simp only [readableWords, BitVec.add_assoc]
  exact ⟨grant 1, grant 2, grant 3, grant 4, grant 5, trivial⟩

structure CompareDone {base : Address} (c : Invocation base) (stage : Comparison) (s : State) : Prop where
  next : Cursor base c.cpu (stage.done s) stage.finish
  memory : (stage.done s).mem = s.mem
  value : (stage.done s).readReg64 (.gpr stage.flag) =
    boolWord (fieldValue s.mem (slot c.cpu stage.first).base == fieldValue s.mem (slot c.cpu 1).base)
  kept : ∀ i : Fin 2, i.val ≠ stage.flag.toNat - 21 →
    (stage.done s).readReg64 (.gpr (BitVec.ofNat 5 (21 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (21 + i.val)))

private theorem compare_framing (stage : Comparison) (s : State) :
    RegisterFrame (fun i => i = 19 || i = 20 || i = 23 || (i = 21 || i = 22) && i != stage.flag.toNat)
      s (stage.done s) := by
  unfold Comparison.done Comparison.state
  rw [← run_append]
  apply decoded_register_frame
  cases stage <;> decide +kernel

private theorem suffix_effect (stage : Comparison) (s : State) :
    let t := runDecoded stage.tail s
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 := by
  cases stage
  all_goals
    refine ⟨rfl, rfl, rfl, ?_⟩
    change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl

theorem compare_stage {base : Address} (c : Invocation base) (stage : Comparison) {s : State}
    (before : Cursor base c.cpu s stage.begin) :
    ∃ events, LinkedExecution (imageAt base) s events (stage.done s) ∧ CompareDone c stage s ∧
      events = decodedEvents stage.head s ++
        compareEvents (s.pc + 16#64) s.sp 6 (slot c.cpu stage.first).base (slot c.cpu 1).base ++
        decodedEvents stage.tail (runDecoded (compareLoop 6) (stage.state s)) := by
  have aligned := work_aligned c before.pointers
  have initial := compare_head stage s aligned
  have headLive := initial.live.trans before.live
  obtain ⟨headCode, tailCode, offsets⟩ := compare_sites_exact stage
  obtain ⟨first, prep⟩ := fragment_replay headCode before.pc (before.context.loaded .wrapper) headLive
  have headPath : LinkedExecution (imageAt base) s first (stage.state s) :=
    replay_linked (routine := Image.wrapper) prep (checkStraightLine_permitted headCode)
  let u := stage.state s
  let v := runDecoded (compareLoop 6) u
  have uPC : u.pc = base + BitVec.ofNat 64 stage.loopOffset := by
    rw [initial.pc, before.pc, Comparison.loopOffset, BitVec.ofNat_add, BitVec.add_assoc]
  have headFirst : u.readReg64 .x13 = (slot c.cpu stage.first).base := by
    rw [initial.first]
    exact before.pointers.address (.work stage.first)
  have headSecond : u.readReg64 .x14 = (slot c.cpu 1).base := by
    rw [initial.second]
    exact before.pointers.address (.work 1)
  have a : readableWords u.mem 6 (u.readReg64 .x13) := by
    rw [initial.memory, headFirst]
    exact read_words_six _ _ (operand_readable c before.context (.work stage.first)).read
  have b : readableWords u.mem 6 (u.readReg64 .x14) := by
    rw [initial.memory, headSecond]
    exact read_words_six _ _ (operand_readable c before.context (.work 1)).read
  have middle := check_loop_linked 6 u offsets uPC (headPath.keeps_code (before.context.loaded .wrapper))
    headLive (by decide) initial.count a b
  have scanned := check_loop 6 u (by decide) initial.count a b
  have vPC : v.pc = base + BitVec.ofNat 64 stage.tailOffset := by
    rw [scanned.pc, if_neg (by decide : (6 : Nat) ≠ 0), uPC, Comparison.loopOffset, Comparison.tailOffset,
      show stage.begin + 40 = (stage.begin + 16) + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨suffixMemory, suffixLive, suffixSP, suffixPC⟩ := suffix_effect stage v
  have live : (runDecoded stage.tail v).status = .Running := by
    rw [suffixLive, scanned.live]
    exact headLive
  obtain ⟨last, tail⟩ := fragment_replay tailCode vPC
    (middle.keeps_code (headPath.keeps_code (before.context.loaded .wrapper))) live
  have tailPath : LinkedExecution (imageAt base) v last (runDecoded stage.tail v) :=
    replay_linked (routine := Image.wrapper) tail (checkStraightLine_permitted tailCode)
  have total := (headPath.append middle).append tailPath
  have endpoint : stage.done s = runDecoded stage.tail v := by rw [Comparison.done, run_append]
  rw [← endpoint] at total
  have mem : (stage.done s).mem = s.mem := by rw [endpoint, suffixMemory, scanned.memory, initial.memory]
  have platform := compare_framing stage s
  have retained : Pointers base c.cpu (stage.done s) := by
    refine ⟨(platform.regs 20#5 (by simp)).trans before.pointers.input,
      (platform.regs 19#5 (by simp)).trans before.pointers.output,
      (platform.regs 23#5 (by simp)).trans before.pointers.exponent, ?_⟩
    rw [endpoint, suffixSP, scanned.sp, initial.sp, before.pointers.work]
  have ctx := before.context.advance total
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
  refine ⟨_, total, ⟨⟨retained, ctx, ?_, endpoint.symm ▸ live⟩, mem, ?_, ?_⟩, ?_⟩
  · rw [endpoint, suffixPC, vPC, Comparison.tailOffset, Comparison.finish,
      show stage.begin + 48 = (stage.begin + 40) + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  · have value := compare_pair_flag u stage.flag (by cases stage <;> decide)
      initial.count initial.zero a b
    rw [initial.memory, headFirst, headSecond] at value
    exact value
  · intro i safe
    apply platform.regs
    cases stage <;> fin_cases i <;> simp_all [Comparison.flag]
  · rw [prep.decoded_events, tail.decoded_events,
      compare_loop_trace 6 u (by decide) initial.count a b,
      initial.pc, initial.sp, headFirst, headSecond]

end Crypto.BlsFp2Sqrt.ARM64
