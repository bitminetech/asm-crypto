import Proofs.BlsG1Uncompress.X86ProfileWrapper
import Proofs.BlsFpNeg.X86StandardEntryPath
import Proofs.BlsFpNeg.X86StandardStatus

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (memoryWords LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.BlsFpNeg (modulus modulusWords negateWords ethlibReference)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode entry_serial entryMoves body zeroStatus prefix_effect
  body_frame clobbers entry_body_serial clear_step entry_body_ethlib prefix_preserves)
open Crypto.ChaCha20.X86_64 (returnInstr return_effect)
open Crypto.BlsFpNeg.X86_64.Standard.ActualRules (EntryPublic EntryGrants imageInstructions entry_path entry_public)

def negateAt (fast : Bool) (base : Val) : Val :=
  base + BitVec.ofInt 64 (if fast then Crypto.BlsG1Uncompress.ADX.x86NegDelta else x86NegDelta)

def negateFamily (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => imageInstructions
  address := fun _ => negateAt fast base
  decoder := fun _ => Crypto.BlsFpNeg.X86_64.Standard.decodeChunk
  form := fun _ => LocalForm
  observes := fun _ => localAccesses
  observes_overlay _ := localAccesses_overlay
  memory_effect := fun {_ i} form s m data live seen reads => local_memory_effect i s m data form live seen reads
  platform form := form.platform

theorem negate_linked {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay imageInstructions
      (negateAt fast base) rights s ops events t) :
    LinkedReplay (negateFamily fast base) rights s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := negateFamily fast base) (r := ()) live fetched form observed grants ih

structure NegateResult (initial out : Cpu) : Prop where
  memory : byteView out.mem = writeWords (byteView initial.mem) (initial.regs.get .rsi)
      (negateWords (memoryWords initial (initial.regs.get .rdi)))
  live : out.ms = none
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  reference : (negateWords (memoryWords initial (initial.regs.get .rdi))).value =
      ethlibReference (memoryWords initial (initial.regs.get .rdi)).bytes

structure NegateEntry (fast : Bool) (base : Val) (rights : Authority) (cpu : Cpu) : Prop where
  pc : cpu.rip = negateAt fast base
  image : loaded imageInstructions (negateAt fast base) cpu
  live : cpu.ms = none
  grants : EntryGrants (negateAt fast base) rights cpu
  wx : ∀ p, rights.executable p → ¬rights.writable p
  constant : memoryWords cpu (cpu.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords
  valid : (memoryWords cpu (cpu.regs.get .rdi)).value < modulus
  linkage : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  separation : ∀ i : Fin 8, 48 ≤ (cpu.regs.get .rsp + BitVec.ofNat 64 i.val - cpu.regs.get .rsi).toNat

theorem negate_preserved (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (apart : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rsi).toNat)
    (i : Fin 6) : (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let mid := execute entryMoves s
  let written := execute body mid
  let cleared := step zeroStatus written
  obtain ⟨_, _, prefixSp, _, prefixLive, _⟩ := prefix_effect s live
  have bodySp : written.regs.get .rsp = s.regs.get .rsp :=
    (body_frame body mid prefixLive (fun _ h => h) .rsp (by simp [clobbers])).trans prefixSp
  obtain ⟨_, running, _⟩ := entry_body_serial s live constant valid
  obtain ⟨clearLive, _, clearMem, clearRegs⟩ := clear_step written (by simpa [written, mid] using running)
  have clearSp : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (step zeroStatus written).regs.get .rsp = _
    rw [clearRegs, Regs.get_set_ne]
    exact bodySp
    decide
  have bodyMemory : byteView written.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) := (entry_body_ethlib s live constant valid).1
  have clearLink : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearSp, show cleared.mem = written.mem from clearMem, byteView_read64, byteView_read64, bodyMemory, writeWords]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (apart i))
  have ready : cleared.stopped = false := by simp [Cpu.stopped, show cleared.ms = none from clearLive]
  have retEffect := return_effect cleared ready (by rw [clearLink]; exact ret)
  have execution : execute fullCode s = step returnInstr cleared := by
    simp only [fullCode, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, cleared, written, mid]
  have hrax : savedReg i ≠ .rax := by revert i; decide +kernel
  have hrdi : savedReg i ≠ .rdi := by revert i; decide +kernel
  have hrsi : savedReg i ≠ .rsi := by revert i; decide +kernel
  have hrsp : savedReg i ≠ .rsp := by revert i; decide +kernel
  have hclobbers : savedReg i ∉ clobbers := by revert i; decide +kernel
  rw [execution, retEffect, Regs.get_set_ne _ _ _ _ (Ne.symm hrsp)]
  change cleared.regs.get (savedReg i) = _
  rw [show cleared.regs = written.regs.set .rax 0 from clearRegs, Regs.get_set_ne _ _ _ _ (Ne.symm hrax)]
  exact (body_frame body mid prefixLive (fun _ h => h) _ hclobbers).trans
    (prefix_preserves s live _ hrax hrdi hrsi)

theorem paired_negate_child {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : NegateEntry fast base rightsA a) (right : NegateEntry fast base rightsB b)
    (same : EntryPublic a b) :
    let x := execute fullCode a
    let y := execute fullCode b
    ∃ events, LinkedReplay (negateFamily fast base) rightsA a events x ∧
      LinkedReplay (negateFamily fast base) rightsB b events y ∧ NegateResult a x ∧ NegateResult b y ∧ events.length ≤ 10000 := by
  obtain ⟨eventsA, runA⟩ := entry_path left.pc left.image left.live left.grants left.wx
  obtain ⟨eventsB, runB⟩ := entry_path right.pc right.image right.live right.grants right.wx
  have matched := entry_public runA runB left.live right.live same left.pc
  rw [← matched] at runB
  obtain ⟨memA, liveA, pcA, spA, zeroA, resultA⟩ := entry_serial a left.live left.constant left.valid left.linkage left.separation
  obtain ⟨memB, liveB, pcB, spB, zeroB, resultB⟩ := entry_serial b right.live right.constant right.valid right.linkage right.separation
  exact ⟨eventsA, negate_linked runA, negate_linked runB, ⟨memA, liveA, pcA, spA, zeroA, negate_preserved a left.live left.constant left.valid left.linkage left.separation, resultA⟩,
    ⟨memB, liveB, pcB, spB, zeroB, negate_preserved b right.live right.constant right.valid right.linkage right.separation, resultB⟩, by rw [runA.event_count]; decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
