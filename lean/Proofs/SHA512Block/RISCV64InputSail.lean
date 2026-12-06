import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64InputBlockLoop
import Proofs.SHA512Block.RISCV64FirstRoundSail
import Proofs.SHA512Block.SailSHA512InputLoopDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (Block)

def byteIterations : Nat → List Op
  | 0 => []
  | n + 1 => byteIteration ++ byteIterations n

def inputWordOps : List Op := inputWordHeader ++ (byteIterations 8 ++ inputWordTail)

def inputBlockOps : Nat → List Op
  | 0 => []
  | n + 1 => inputBlockOps n ++ inputWordOps

set_option maxRecDepth 8192 in
theorem inputFragments_checked :
    checkFragment inputLoopImage 0 inputWordHeader = true ∧
      checkFragment inputLoopImage 4 byteIteration = true ∧
      checkFragment inputLoopImage 0x16 inputWordTail = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem inputLoop_scalar :
    (inputLoopImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

attribute [local irreducible] byteIteration inputWordHeader inputWordTail

private theorem execute_byte_iterations (s : CPU) (n : Nat) :
    execute (byteIterations n) s = runInputBytes n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [byteIterations, runInputBytes, execute_append, ih]

theorem execute_input_word (s : CPU) :
    execute inputWordOps s = runInputWord s := by
  simp only [inputWordOps, runInputWord, execute_append, execute_byte_iterations]

theorem execute_input_words (s : CPU) (n : Nat) :
    execute (inputBlockOps n) s = loadWords s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inputBlockOps, loadWords, execute_append, ih, execute_input_word]

private theorem byteIterations_replay {base : Addr} (s : CPU) (n : Nat) (bound : n ≤ 8)
    (pc : s.pc = base + 4#64) (count : s.reg 29#5 = BitVec.ofNat 64 n)
    (loaded : loaded inputLoopImage base s) (exec : CodeGrants inputLoopImage base s)
    (data : DataGrants (byteIterations n) s) :
    ∃ events, Replay inputLoopImage base s (byteIterations n) events (runInputBytes n s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    simp only [byteIterations, dataGrants_append] at data
    obtain ⟨front, ran⟩ := fragment_replay inputFragments_checked.2.1 pc loaded exec data.1
    let next := execute byteIteration s
    have step := byteIteration_effect s n (by omega) count
    by_cases last : n = 0
    · subst n
      exact ⟨front ++ [], ran.append (.nil next)⟩
    · have nextPC : next.pc = base + 4#64 := by
        change (execute byteIteration s).pc = _
        rw [step.2.2.2.2, if_neg last, BitVec.add_zero, pc]
      have nextReady := ran.keeps_code loaded exec
      obtain ⟨tail, more⟩ := ih next (by omega) nextPC step.2.2.1 nextReady.1 nextReady.2 data.2
      exact ⟨front ++ tail, ran.append more⟩

private theorem inputWord_replay {base : Addr} (s : CPU) (pc : s.pc = base)
    (loaded : loaded inputLoopImage base s) (exec : CodeGrants inputLoopImage base s)
    (data : DataGrants inputWordOps s) :
    ∃ events, Replay inputLoopImage base s inputWordOps events (runInputWord s) := by
  simp only [inputWordOps, dataGrants_append, execute_byte_iterations] at data
  let header := execute inputWordHeader s
  have loc : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨fore, first⟩ := fragment_replay inputFragments_checked.1 loc loaded exec data.1
  have atBytes : header.pc = base + 4#64 := by simp [header, inputWordHeader_effect, pc]
  have count : header.reg 29#5 = 8#64 := by simp [header, inputWordHeader_effect]
  have init : header.reg 5#5 = 0#64 := by simp [header, inputWordHeader_effect]
  have ready := first.keeps_code loaded exec
  obtain ⟨middle, parsed⟩ := byteIterations_replay header 8 (by decide) atBytes count ready.1 ready.2 data.2.1
  let beforeStore := runInputBytes 8 header
  have after := parsed.keeps_code ready.1 ready.2
  have parser := runInputBytes_effect 8 header (by decide) count [] init
  have atTail : beforeStore.pc = base + 0x16#64 := by
    have computed : beforeStore.pc = header.pc + 18#64 := parser.2.2.2.2
    rw [computed, atBytes, BitVec.add_assoc]
    rfl
  obtain ⟨back, stored⟩ := fragment_replay inputFragments_checked.2.2 atTail after.1 after.2 data.2.2
  exact ⟨fore ++ (middle ++ back), first.append (parsed.append stored)⟩

theorem inputBlock_replay (s : CPU) (layout : InitialScheduleLayout s)
    (counter : s.reg 28#5 = 16#64) (n : Nat) (fit : n ≤ 16)
    (loaded : loaded inputLoopImage s.pc s) (exec : CodeGrants inputLoopImage s.pc s)
    (data : DataGrants (inputBlockOps n) s) :
    ∃ events, Replay inputLoopImage s.pc s (inputBlockOps n) events (loadWords s n) := by
  induction n with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    simp only [inputBlockOps, dataGrants_append, execute_input_words] at data
    obtain ⟨front, ran⟩ := ih (by omega) data.1
    have opener := ran.keeps_code loaded exec
    let next := loadWords s n
    have state := loadWords_effect s layout counter n (by omega)
    have pc : next.pc = s.pc := by simpa [show n ≠ 16 by omega] using state.pc
    obtain ⟨last, ready⟩ := inputWord_replay next pc opener.1 opener.2 data.2
    exact ⟨front ++ last, ran.append ready⟩

theorem input_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : ScheduledExecution inputLoopImage base env tick s ops events out)
    (facts : SailScheduleFacts inputLoopImage base env tick s ops)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  apply path.to_sail facts inputLoop_scalar _ board view
  intro machine i profile inside
  apply sha512inputloopDecodeAtStarts machine profile i
  have starts : (List.range inputLoopImage.length) = checkedSHA512InputLoopStarts :=
    Option.some.inj sha512inputloopDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

theorem inputBlock_sail (s : CPU) (block : Block) (layout : InitialScheduleLayout s)
    (counter : s.reg 28#5 = 16#64)
    (encoded : ∀ i : Fin 16, messageWord s.mem (s.reg 11#5) i.val = block.get i)
    (image : loaded inputLoopImage s.pc s) (exec : CodeGrants inputLoopImage s.pc s)
    (grants : DataGrants (inputBlockOps 16) s)
    (placement : ChunkCodePlacement inputLoopImage s.pc s.mem)
    (window : ∀ events, Replay inputLoopImage s.pc s (inputBlockOps 16) events (loadWords s 16) →
      ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory 0
        m s events actual (loadWords s 16) ∧
      StateAgrees actual (loadWords s 16) ∧ SystemRegistersAgree m actual ∧
      StoredSchedule (loadWords s 16).mem (s.reg 25#5) block.toArray := by
  obtain ⟨events, replay⟩ := inputBlock_replay s layout counter 16 (by decide) image exec grants
  let scheduled := Crypto.SHA512Block.RISCV64.Replay.unchangedMemory replay 0
  have facts := scheduled.placement image placement (fun _ _ => trivial)
    (fun _ _ h => h) (window events replay)
  obtain ⟨actual, run, related, system⟩ := input_scheduled_sail scheduled facts board view
  exact ⟨events, actual, run, related, system, loadWords_stored s block layout counter encoded⟩

theorem inputBlock_borrowed_decode (machine : Machine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < inputLoopImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk inputLoopImage machine i := by
  apply sha512inputloopDecodeAtStarts machine profile i
  have starts : (List.range inputLoopImage.length) = checkedSHA512InputLoopStarts :=
    Option.some.inj sha512inputloopDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
theorem inputBlock_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (layout : InitialScheduleLayout s) (counter : s.reg 28#5 = 16#64)
    (place : SegmentAccess inputLoopImage (inputBlockOps 16) s (loadWords s 16)) : ScopedSeedPhase scope s (loadWords s 16) := by
  obtain ⟨events, path⟩ := inputBlock_replay s layout counter 16 (by decide) place.imageBytes place.executable place.grants
  exact ScopedSeedPhase.replay place path inputLoop_scalar inputBlock_borrowed_decode

end Crypto.SHA512Block.RISCV64
