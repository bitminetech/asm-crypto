import Proofs.SHA512Update.ARM64Unaligned

namespace Crypto.SHA512Update.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation dataAccesses addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (seedCopyByte)

def byteEvents (pc stack source target left : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, stack, stack, [⟨false, source, 1⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, stack, stack, [⟨true, target, 1⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, stack, stack, []⟩,
    ⟨pc + 12#64, pc + (if left = 1#64 then 16#64 else 0#64), stack, stack, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unaligned_byte_events (s : Arm64.State)
    (r : s.mem.canRead (s.readReg64 .x20) 1 = true)
    (w : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    decodedEvents unalignedByte s =
      byteEvents s.pc s.sp (s.readReg64 .x20) (s.readReg64 .x11) (s.readReg64 .x10) := by
  have outcome := unaligned_byte_effect s r w
  have exit : (runDecoded unalignedByte s).pc = _ := outcome.cursor
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at r w
  have whole :
      decodedEvents unalignedByte s =
        [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x20, 1⟩]⟩,
         ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, [⟨true, s.readReg64 .x11, 1⟩]⟩,
         ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩,
         ⟨s.pc + 12#64, (runDecoded unalignedByte s).pc, s.sp, s.sp, []⟩] := by
    simp (config := {decide := true}) [unalignedByte, seedCopyByte, decodedEvents, instructionObservation,
      dataAccesses, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setPC,
      Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, BitVec.add_assoc, r, w]
    split <;> rfl
  rw [whole, exit]
  rfl

def unalignedCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => unalignedCode n ++ unalignedByte

theorem unaligned_local (n : Nat) : (unalignedCode n).all localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unalignedCode, List.all_append, ih, Bool.true_and]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unaligned_prefix_matched {base : Word} {s t : Arm64.State}
    (a : UnalignedCopyGrants s) (b : UnalignedCopyGrants t)
    (pcS : s.pc = base + 256#64) (pcT : t.pc = base + 256#64)
    (textS : (program base).CodeLoaded s.mem) (textT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (stack : s.sp = t.sp) (source : s.readReg64 .x20 = t.readReg64 .x20)
    (dest : s.readReg64 .x11 = t.readReg64 .x11) (n : Nat) (fit : n ≤ 128) :
    ∃ events, Replay (program base) s (unalignedCode n) events (unalignedPrefix s n) ∧
      Replay (program base) t (unalignedCode n) events (unalignedPrefix t n) := by
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT⟩
  | succ n ih =>
    obtain ⟨past, priorS, priorT⟩ := ih (by omega)
    let u := unalignedPrefix s n
    let v := unalignedPrefix t n
    let i : Fin 128 := ⟨n, by omega⟩
    have d := unaligned_prefix_effect s a n (by omega)
    have e := unaligned_prefix_effect t b n (by omega)
    have uPC : u.pc = base + 256#64 := by
      have loc := d.cursor
      simpa only [if_neg (by omega : n ≠ 128), BitVec.add_zero, pcS] using loc
    have vPC : v.pc = base + 256#64 := by
      have loc := e.cursor
      simpa only [if_neg (by omega : n ≠ 128), BitVec.add_zero, pcT] using loc
    have uSrc : u.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n := d.body.source
    have vSrc : v.readReg64 .x20 = t.readReg64 .x20 + BitVec.ofNat 64 n := e.body.source
    have uDest : u.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n := d.body.target
    have vDest : v.readReg64 .x11 = t.readReg64 .x11 + BitVec.ofNat 64 n := e.body.target
    have uRead : u.mem.canRead (u.readReg64 .x20) 1 = true := uSrc ▸ d.body.read _ _ (a.read i)
    have vRead : v.mem.canRead (v.readReg64 .x20) 1 = true := vSrc ▸ e.body.read _ _ (b.read i)
    have uWrite : u.mem.canWrite (u.readReg64 .x11) 1 = true := uDest ▸ (d.body.write _ _).trans (a.write i)
    have vWrite : v.mem.canWrite (v.readReg64 .x11) 1 = true := vDest ▸ (e.body.write _ _).trans (b.write i)
    have finalS : (runDecoded unalignedByte u).status = .Running :=
      (unaligned_byte_effect u uRead uWrite).status.trans (d.body.status.trans liveS)
    have finalT : (runDecoded unalignedByte v).status = .Running :=
      (unaligned_byte_effect v vRead vWrite).status.trans (e.body.status.trans liveT)
    obtain ⟨events, lastS⟩ := fragment_replay unaligned_checked.2.2 uPC
      (priorS.keeps_code (unaligned_local n) textS) finalS
    obtain ⟨_, lastT⟩ := fragment_replay unaligned_checked.2.2 vPC
      (priorT.keeps_code (unaligned_local n) textT) finalT
    have sp : u.sp = v.sp := d.body.stack.trans (stack.trans e.body.stack.symm)
    have count : u.readReg64 .x10 = v.readReg64 .x10 := d.body.left.trans e.body.left.symm
    have same : decodedEvents unalignedByte u = decodedEvents unalignedByte v := by
      rw [unaligned_byte_events u uRead uWrite, unaligned_byte_events v vRead vWrite,
        uPC, vPC, sp, uSrc, vSrc, source, uDest, vDest, dest, count]
    have observations := lastS.decoded_events.trans (same.trans lastT.decoded_events.symm)
    exact ⟨past ++ events, priorS.append lastS, priorT.append (observations.symm ▸ lastT)⟩

end Crypto.SHA512Update.ARM64
