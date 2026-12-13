import Proofs.Ed25519Verify.X86EarlyExit
import Proofs.Ed25519Verify.X86Transfers
import Proofs.Ed25519Verify.X86Saved

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event MemoryEffect savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.SHA512Block.X86_64 (blockObservation)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Native (Replay)

structure Cursor (base : Val) (root : Cpu) (scope : BorrowScope) (seen : List Event) (s : Cpu) (off : Nat) : Prop where
  replay : Replay scope root seen s
  regs : OuterRegisters root s
  pc : s.rip = base + BitVec.ofNat 64 off
  live : s.ms = none
  saved : KeepsSaved root s

theorem Cursor.advance {base root scope seen s t off next events}
    (c : Cursor base root scope seen s off)
    (replay : Replay scope s events t) (pc : t.rip = base + BitVec.ofNat 64 next)
    (live : t.ms = none) (sp : t.regs.get .rsp = s.regs.get .rsp)
    (abi : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i))
    (save : ∀ j < 48, t.mem.read (savedBase root + BitVec.ofNat 64 j) =
      s.mem.read (savedBase root + BitVec.ofNat 64 j)) :
    Cursor base root scope (seen ++ events) t next :=
  ⟨c.replay.append replay, c.regs.preserve sp abi, pc, live, c.saved.ofFrame save⟩

theorem EntryInput.canonicalContinuation {profile base scope root}
    (c : EntryInput profile base scope root) (stage : Stage) :
    canonical (stage.continuation base) = true :=
  c.frameInput.canonical _ (c.ownsText (stage.site + 5) (by cases stage <;> decide +kernel))

theorem EntryInput.childFrame {profile base scope root s off seen} (c : EntryInput profile base scope root)
    (stage : Stage) (cursor : Cursor base root scope seen s off) (start : off = stage.start)
    (target : canonical (stage.address base) = true)
    (p : Val) (away : ¬(regionSlice (frame root) 1168 8).Contains p) :
    (stage.entry s).mem.read p = s.mem.read p := by
  have effect := stage.enter_effect base s (start ▸ cursor.pc) cursor.live target
  rw [effect, cursor.regs.stack, BitVec.sub_sub]
  let w : MemoryEffect := .write .q (root.regs.get .rsp - 672#64) (stage.continuation base)
  change (w.apply s.mem).read p = _
  apply w.frame
  rintro ⟨j, fit, eq⟩
  change j < 8 at fit
  have slice : regionSlice (frame root) 1168 8 = ⟨root.regs.get .rsp - 672#64, 8⟩ :=
    stackRegion_slice (root.regs.get .rsp) 1840 1168 8 (by decide)
  apply away
  rw [slice, eq]
  exact caller_region_contains_offset _ (slice ▸ regionSlice_valid _ _ _ c.frameValid
    (by change _ ≤ 1840; decide)) j fit

theorem EntryInput.childSaved {profile base scope root s seen} {stage : Stage} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s stage.start) (target : canonical (stage.address base) = true) :
    KeepsSaved root (stage.entry s) :=
  cursor.saved.ofFrame (fun j fit => c.childFrame stage cursor rfl target _
    (c.savedOutside (off := 1168) (len := 8) (by decide) j fit))

theorem EntryInput.acceptGates {profile base scope root t earlier}
    (c : EntryInput profile base scope root)
    (ran : Replay scope root earlier t) (done : DecodeResult base root (decoderChild root) t)
    (good : (decodeCalls (inputBytes root)).isSome = true)
    (low : ofLE (signatureS root) < ScalarAdd.order) :
    Cursor base root scope (earlier ++ keyTrace base true ++ blockObservation scalarGateCode (keyGate t))
      (scalarGate (keyGate t)) 104 := by
  have status0 : t.regs.get .rax = 0#64 := by
    rw [done.status, c.rootDecodeBytes, good]
    rfl
  obtain ⟨gate, regs, live, pc, _, memory⟩ :=
    c.keyGateRun ran (c.decodedRegisters done) done.pc done.live
  simp only [status0, decide_true, if_true] at gate pc
  obtain ⟨scalar, gRegs, gLive, gPC, gMemory⟩ := c.scalarGateRun (ran.append gate) regs pc live
  rw [if_pos low] at gPC
  refine ⟨(ran.append gate).append scalar, gRegs, gPC, gLive, (c.decodedSaved done).ofFrame ?_⟩
  intro j fit
  rw [gMemory, memory]

end Crypto.Ed25519.Verify.X86_64
