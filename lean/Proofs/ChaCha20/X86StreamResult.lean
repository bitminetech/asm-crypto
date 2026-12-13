import Proofs.ChaCha20.X86Stream
import Proofs.ChaCha20.X86XorFrame
import Proofs.ChaCha20.StreamBuffer
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_read64 savedReg)
open Crypto.HMACSHA256.X86_64
  (enteredFrame restoredState savedBase savedOffset frame_saved_outside frame_saved_word)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_of_cell)

def runXor (s : Cpu) : Cpu :=
  let start := execute xorEnter s
  execute xorReturn (runChunks ((streamLength start + 63) / 64) start)

structure XorEntry (s : Cpu) : Prop where
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stream : StreamEntry (streamSetup s)
  counter : (streamCounter (streamSetup s)).toNat + (streamLength (streamSetup s) + 63) / 64 ≤ 2 ^ 32
  keyStack : ∀ i < 32, 48 ≤ (atByte (s.regs.get .rdi) i - savedBase s).toNat
  nonceStack : ∀ i < 12, 48 ≤ (atByte (s.regs.get .rsi) i - savedBase s).toNat
  sourceStack : ∀ i < (s.regs.get .r9).toNat, 48 ≤ (atByte (s.regs.get .rcx) i - savedBase s).toNat
  saveTarget : ∀ i < 56, streamLength (streamSetup s) ≤ (atByte (savedBase s) i - targetBase (streamSetup s)).toNat

structure XorResult (s out : Cpu) : Prop where
  reference : Crypto.Reference.chacha20Xor (readBytes (byteView s.mem) (s.regs.get .rdi) 32)
    (UInt32.ofBitVec ((s.regs.get .rdx).setWidth 32)) (readBytes (byteView s.mem) (s.regs.get .rsi) 12)
    (buffer (byteView s.mem) (s.regs.get .rcx) (s.regs.get .r9).toNat) =
      .ok (buffer (byteView out.mem) (s.regs.get .r8) (s.regs.get .r9).toNat)
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saves : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  exterior : ∀ p, 128 ≤ (p - (s.regs.get .rsp - 128#64)).toNat →
    (s.regs.get .r9).toNat ≤ (p - s.regs.get .r8).toNat → out.mem.read p = s.mem.read p

private theorem frame_live (s : Cpu) : (enteredFrame .entry s).ms = s.ms := by
  simp [enteredFrame, Crypto.HMACSHA256.X86_64.reserveFrame,
    Crypto.HMACSHA256.X86_64.saveSlots, Crypto.HMACSHA256.X86_64.saveRegister]

theorem stream_setup_registers (s : Cpu) (live : s.ms = none) :
    let t := streamSetup s
    t.regs.get .rsp = s.regs.get .rsp - 120#64 ∧ t.mem = (enteredFrame .entry s).mem ∧
    streamKey t = s.regs.get .rdi ∧ streamNonce t = s.regs.get .rsi ∧
    streamCounter t = UInt32.ofBitVec ((s.regs.get .rdx).setWidth 32) ∧
    sourceBase t = s.regs.get .rcx ∧ targetBase t = s.regs.get .r8 ∧ streamLength t = (s.regs.get .r9).toNat := by
  have state := stream_setup_effect (enteredFrame .entry s) ((frame_live s).trans live)
  change streamSetup s = _ at state
  simp (config := { decide := true }) [state, installedArgs, streamKey, streamNonce, streamCounter, sourceBase,
    targetBase, streamLength, Crypto.HMACSHA256.X86_64.entered_frame_register,
    Crypto.HMACSHA256.X86_64.entered_frame_stack, Crypto.HMACSHA256.X86_64.HmacRoutine.locals,
    BitVec.sub_sub]

private theorem frame_distances (s : Cpu) (live : s.ms = none) (i : Nat) (inside : i < 56) :
    outsideScratch (streamSetup s) (atByte (savedBase s) i) := by
  have sp := (stream_setup_registers s live).1
  have saved : savedBase s = atByte ((streamSetup s).regs.get .rsp) 72 := by
    rw [sp]
    simp [savedBase, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have call : savedBase s = atByte (callStack (streamSetup s)) 80 := by
    rw [callStack, sp]
    simp [savedBase, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [saved, atByte_add, atByte_delta _ _ (by omega)]
    omega
  · rw [call, atByte_add, atByte_delta _ _ (by omega)]
    omega

private theorem original_bytes (s : Cpu) (live : s.ms = none) (p : Val) (n : Nat)
    (apart : ∀ i < n, 48 ≤ (atByte p i - savedBase s).toNat) :
    readBytes (byteView (streamSetup s).mem) p n = readBytes (byteView s.mem) p n := by
  rw [(stream_setup_registers s live).2.1]
  apply Vector.ext
  intro i hi
  have byte := frame_saved_outside .entry s (atByte p i) (apart _ hi)
  rw [← byteView_read, ← byteView_read] at byte
  simpa only [readBytes, Vector.getElem_ofFn, atByte] using congrArg UInt8.ofBitVec byte

attribute [local irreducible] execute runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem xor_serial (s : Cpu) (entry : XorEntry s) : XorResult s (runXor s) := by
  let start := streamSetup s
  let done := runChunks ((streamLength start + 63) / 64) start
  have report : StreamResult start done := stream_body _ start rfl entry.stream
  have ⟨sp, memory, key, nonce, counter, source, target, count⟩ := stream_setup_registers s entry.live
  have doneSP : done.regs.get .rsp = s.regs.get .rsp - 120#64 := report.stack.trans sp
  have doneMS : done.ms = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp report.live)
  have sameSaved (i : Nat) (inside : i < 56) :
      (byteView done.mem).cells (atByte (savedBase s) i) =
        (byteView (enteredFrame .entry s).mem).cells (atByte (savedBase s) i) := by
    rw [← memory]
    exact report.exterior _ (frame_distances s entry.live i inside) (entry.saveTarget i inside)
  have stackWord (i : Nat) (fits : i + 8 ≤ 56) :
      done.mem.readSize .q (atByte (savedBase s) i) =
        (enteredFrame .entry s).mem.readSize .q (atByte (savedBase s) i) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have := j.isLt
    have agree := sameSaved (i + j.val) (by omega)
    rw [← atByte_add] at agree
    exact agree
  have linkAddr : done.regs.get .rsp + 120#64 = atByte (savedBase s) 48 := by
    rw [doneSP]
    simp [savedBase, atByte, BitVec.sub_add_cancel]
  have link : done.mem.readSize .q (done.regs.get .rsp + 120#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [linkAddr, stackWord _ (by decide)]
    have address : atByte (savedBase s) 48 = s.regs.get .rsp := by
      simp [savedBase, atByte, BitVec.sub_add_cancel]
    rw [address]
    apply Mem.readN_congr
    intro j hi
    change j < 8 at hi
    rw [← address]
    change (enteredFrame .entry s).mem.read (atByte (atByte (savedBase s) 48) j) =
      s.mem.read (atByte (atByte (savedBase s) 48) j)
    rw [atByte_add]
    exact frame_saved_outside .entry s _ (by rw [atByte_delta _ _ (by omega)]; omega)
  let returning := step xorSuccess done
  have ⟨running, memoryEq, spEq, status⟩ := xor_success_projections done doneMS
  change returning.ms = none at running
  change returning.mem = done.mem at memoryEq
  change returning.regs.get .rsp = done.regs.get .rsp at spEq
  change returning.regs.get .rax = 0#64 at status
  have ⟨restoredSP, restoredPC, restoredMem⟩ :=
    Crypto.HMACSHA256.X86_64.restored_stack_and_link returning 72#64 4
  rw [spEq] at restoredSP
  rw [memoryEq, spEq] at restoredPC
  rw [memoryEq] at restoredMem
  have actual : execute xorReturn done = restoredState returning 72#64 4 :=
    epilogue_effect done doneMS (by rw [link]; exact entry.link)
  rw [runXor, prologue_effect _ entry.live]
  change XorResult s (execute xorReturn done)
  rw [actual]
  refine ⟨?_, ?_, ?_, (Crypto.HMACSHA256.X86_64.restored_live _ _ _).trans running,
    (Crypto.HMACSHA256.X86_64.restored_status _ _ _).trans status, ?_, ?_⟩
  · rw [restoredMem]
    have proof := buffer_reference (byteView start.mem) (byteView done.mem) (streamKey start) (streamNonce start)
      (sourceBase start) (targetBase start) (streamCounter start) (streamLength start) entry.counter report.bytes
    rw [key, nonce, counter, source, target, count, original_bytes _ entry.live _ _ entry.keyStack,
      original_bytes _ entry.live _ _ entry.nonceStack] at proof
    have input : readBytes (byteView start.mem) (s.regs.get .rcx) (s.regs.get .r9).toNat =
        readBytes (byteView s.mem) (s.regs.get .rcx) (s.regs.get .r9).toNat :=
      original_bytes _ entry.live _ _ entry.sourceStack
    simpa only [buffer, input] using proof
  · exact restoredPC.trans (by simpa only [BitVec.add_assoc] using link)
  · rw [restoredSP, doneSP]
    simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · intro i
    rw [Crypto.HMACSHA256.X86_64.restored_register, memoryEq, spEq]
    have address : done.regs.get .rsp + 72#64 = savedBase s := by
      rw [doneSP]
      simp [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [address]
    change done.mem.readSize .q (atByte (savedBase s) (savedOffset i)) = _
    rw [stackWord _ (by have := i.isLt; unfold savedOffset; omega)]
    exact frame_saved_word .entry s i
  · intro p frame output
    let low := s.regs.get .rsp - 128#64
    change 128 ≤ (p - low).toNat at frame
    have scratch : start.regs.get .rsp = low + 8#64 := by
      rw [sp]
      simp only [low, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have linkFloor : callStack start = low := by rw [callStack, scratch, BitVec.add_sub_cancel]
    have savesBase : savedBase s = low + 80#64 := by
      simp only [savedBase, low, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have outside : outsideScratch start p := by
      rw [outsideScratch, scratch, linkFloor, copy_offset_distance p low 8 (by exact Nat.le_trans (by decide) frame)]
      omega
    have result := report.exterior p outside (by rwa [target, count])
    rw [restoredMem]
    rw [← byteView_read done.mem p]
    exact (read8_of_cell p result).trans (by
      rw [byteView_read, memory]
      apply frame_saved_outside
      rw [savesBase, copy_offset_distance p low 80 (by exact Nat.le_trans (by decide) frame)]
      omega)

end Crypto.ChaCha20.X86_64
