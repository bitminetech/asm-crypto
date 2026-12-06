import Proofs.Ed25519PublicKey.X86SHACompressorLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link savedBase savedOffset restoredState restored_register frame_saved_word
  frame_saved_memory frame_saved_outside store64_outside)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution)
open Crypto.X86_64 (savedReg byteView_read)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem delta (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
private theorem savedByte (s prepared done exit : Cpu)
    (entry : BlockEntryView s prepared) (digest : X86CompressorProgress prepared done)
    (ret : BlockStopView done exit) (hash : prepared.regs.get .rdi = s.regs.get .rsp + 72#64)
    (i : Fin 6) (j : Fin 8) :
    exit.mem.read (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) =
      (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read
        (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) := by
  let sp := s.regs.get .rsp
  let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
  let off := -48#64 + (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)
  have addr : p = sp + off := by simp only [p, savedBase, off, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have prepStack : prepared.regs.get .rsp = sp + (-696#64) := by
    rw [entry.stack, callerStack]
    simp only [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have count : prepared.regs.get .rsp + 640#64 = sp + (-56#64) := by
    rw [prepStack, BitVec.add_assoc]
    rfl
  have dist (k : Val) : (p - (sp + k)).toNat = (off - k).toNat := by rw [addr, delta]
  have countGap : 8 ≤ (p - (sp + (-56#64))).toNat := by
    rw [dist]
    exact (show ∀ (i : Fin 6) (j : Fin 8), 8 ≤
      (-48#64 + (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) - (-56#64)).toNat by decide +kernel) i j
  have tail : exit.mem.read p = done.mem.read p := by
    rw [ret.memory, digest.stack, count]
    exact store64_outside _ _ _ _ countGap
  have rounds : done.mem.read p = prepared.mem.read p := by
    rw [← byteView_read, ← byteView_read]
    apply read8_of_cell
    apply digest.outside
    · rw [prepStack, dist]
      exact (show ∀ (i : Fin 6) (j : Fin 8), 640 ≤
        (-48#64 + (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) - (-696#64)).toNat by decide +kernel) i j
    · rw [hashAddress, hash, dist]
      exact (show ∀ (i : Fin 6) (j : Fin 8), 64 ≤
        (-48#64 + (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) - 72#64).toNat by decide +kernel) i j
  have before : prepared.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := by
    rw [entry.memory, ← entry.stack, count]
    exact store64_outside _ _ _ _ countGap
  exact tail.trans (rounds.trans before)

private theorem restoreRegister (s exit : Cpu) (sp : exit.regs.get .rsp = callerStack s 648#64)
    (live : exit.ms = none)
    (target : canonical (exit.mem.readSize .q (exit.regs.get .rsp + 648#64 + 48#64)) = true) (i : Fin 6)
    (saved : exit.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i)) :
    (run blockRestoreCode exit).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  rw [show run blockRestoreCode exit = restoredState exit 648#64 7 from caller_leave_execution _ _ _ live target,
    restored_register, sp, callerStack, BitVec.sub_add_cancel]
  exact saved

private theorem savedCompressorProgress (s : Cpu) (data : CompressionInput (blockPrepared s)) :
    X86CompressorProgress (blockPrepared s) (blockCompressed s) :=
  compressorDigest_progress (blockPrepared s) data

attribute [local irreducible] blockCompressed blockReturning

set_option maxRecDepth 8192 in
theorem blockReturned_savedReg (s : Cpu) (inv : OneBlockData s)
    (hash : (blockPrepared s).regs.get .rdi = s.regs.get .rsp + 72#64) (i : Fin 6) :
    (blockReturned s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let prepared := blockPrepared s
  let done := blockCompressed s
  let exit := blockReturning s
  have entry : BlockEntryView s prepared := blockPrepared_effect s inv.count inv.live
  have digest : X86CompressorProgress prepared done := savedCompressorProgress s inv.compress
  have tail : BlockStopView done exit := returningView s inv
  have sp := Eq.trans (show exit.regs.get .rsp = done.regs.get .rsp from tail.stack)
    (Eq.trans (show done.regs.get .rsp = prepared.regs.get .rsp from digest.stack) entry.stack)
  have restored : exit.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    rw [← frame_saved_word .entry s i, frame_saved_memory]
    apply Mem.readN_congr
    intro j fit
    exact savedByte s prepared done exit entry digest tail hash i ⟨j, fit⟩
  exact restoreRegister s exit sp tail.live inv.returnCanonical i restored

private theorem blockExit_memory (exit : Cpu)
    (live : exit.ms = none)
    (target : canonical (exit.mem.readSize .q (exit.regs.get .rsp + 648#64 + 48#64)) = true) :
    (run blockRestoreCode exit).mem = exit.mem :=
  (congrArg Cpu.mem (caller_leave_execution exit 648#64 7 live target)).trans
    (restored_stack_and_link exit 648#64 7).2.2

set_option maxRecDepth 8192 in
private theorem blockBody_keepsByte (s prepared done exit : Cpu)
    (entry : BlockEntryView s prepared) (digest : X86CompressorProgress prepared done)
    (ret : BlockStopView done exit) (p : Val)
    (before : 48 ≤ (p - savedBase s).toNat)
    (frame : 640 ≤ (p - prepared.regs.get .rsp).toNat)
    (hash : 64 ≤ (p - hashAddress prepared).toNat)
    (count : 8 ≤ (p - frameCount prepared).toNat) :
    exit.mem.read p = s.mem.read p := by
  have stop : exit.mem.read p = done.mem.read p := by
    rw [ret.memory, digest.stack, show prepared.regs.get .rsp + 640#64 = frameCount prepared from rfl]
    exact store64_outside _ _ _ _ count
  have rounds : done.mem.read p = prepared.mem.read p := by
    rw [← byteView_read, ← byteView_read]
    exact read8_of_cell p (digest.outside p frame hash)
  have setup : prepared.mem.read p = s.mem.read p := by
    rw [entry.memory, ← entry.stack, show prepared.regs.get .rsp + 640#64 = frameCount prepared from rfl, store64_outside _ _ _ _ count,
      ← frame_saved_memory .entry s]
    exact frame_saved_outside .entry s p before
  exact stop.trans (rounds.trans setup)

set_option maxRecDepth 8192 in
theorem blockReturned_keepsByte (s : Cpu) (inv : OneBlockData s) (p : Val)
    (before : 48 ≤ (p - savedBase s).toNat)
    (frame : 640 ≤ (p - (blockPrepared s).regs.get .rsp).toNat)
    (hash : 64 ≤ (p - hashAddress (blockPrepared s)).toNat)
    (count : 8 ≤ (p - frameCount (blockPrepared s)).toNat) :
    (blockReturned s).mem.read p = s.mem.read p := by
  have digest := savedCompressorProgress s inv.compress
  have stop := returningView s inv
  have held := blockBody_keepsByte s (blockPrepared s) (blockCompressed s) (blockReturning s)
    (blockPrepared_effect s inv.count inv.live) digest stop p before frame hash count
  have memory : (blockReturned s).mem = (blockReturning s).mem :=
    blockExit_memory (blockReturning s) stop.live inv.returnCanonical
  rw [memory]
  exact held

end Crypto.Ed25519.PublicKey.X86_64
