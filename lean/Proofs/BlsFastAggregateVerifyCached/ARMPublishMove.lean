import Proofs.BlsFastAggregateVerifyCached.ARMPublish

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Publish

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.ARM64 (copyPair pairSource pairTarget copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copiedRegion)

theorem steady_pair (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded copyPair s
    Steady s out := by
  dsimp only
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  constructor <;> simp (config := {decide := true}) [copyPair, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]

theorem steady_prefix {size : Nat} (s : Arm64.State)
    (d : (copiedRegion (pairTarget s) size).Valid) (r : (copiedRegion (pairSource s) size).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) size).Disjoint (copiedRegion (pairSource s) size))
    (readable : ∀ i : Fin size, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin size, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : 2 * n ≤ size) :
    Steady s (runDecoded (List.replicate n copyPair).flatten s) := by
  induction n with
  | zero => exact by constructor <;> rfl
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := copy_prefix s d r shares readable writable n (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < size := by omega
    have fitHigh : 2 * n + 1 < size := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩

    have step := steady_pair mid rl rh wl wh
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    exact (ih (by omega)).trans step

def keyMove := keyHead ++ (List.replicate 3 copyPair).flatten

theorem key_move (s : State) (b : Buffers (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6)
    (a : CopyAccess s.mem (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6) :
    let t := runDecoded keyMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.readReg64 .x28+8#64) (s.readReg64 .x27) 6 ∧ t.pc = s.pc+32#64 := by
  rw [keyMove,run_append]
  let u := runDecoded keyHead s
  obtain ⟨h,m,pc,source,target⟩ := key_head s
  have z : Buffers (pairTarget u) (pairSource u) 6 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 6 := by rw [target,source,m]; exact a
  have k := copy_prefix u z.target z.source (.inr z.apart) w.read w.write 3 (by decide)
  refine ⟨h.trans (steady_prefix u z.target z.source (.inr z.apart) w.read w.write 3 (by decide)),?_,?_⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

def pointMove := pointHead ++ (List.replicate 6 copyPair).flatten

theorem point_move (s : State) (b : Buffers (s.readReg64 .x28+56#64) (s.sp + 144#64) 12)
    (a : CopyAccess s.mem (s.readReg64 .x28+56#64) (s.sp + 144#64) 12) :
    let t := runDecoded pointMove s
    Steady s t ∧ t.mem = copyWords s.mem (s.readReg64 .x28+56#64) (s.sp + 144#64) 12 ∧ t.pc = s.pc+56#64 := by
  rw [pointMove,run_append]
  let u := runDecoded pointHead s
  obtain ⟨h,m,pc,source,target⟩ := point_head s
  have z : Buffers (pairTarget u) (pairSource u) 12 := by rw [target,source]; exact b
  have w : CopyAccess u.mem (pairTarget u) (pairSource u) 12 := by rw [target,source,m]; exact a
  have k := copy_prefix u z.target z.source (.inr z.apart) w.read w.write 6 (by decide)
  refine ⟨h.trans (steady_prefix u z.target z.source (.inr z.apart) w.read w.write 6 (by decide)),?_,?_⟩
  · rw [k.memory,m,target,source]
  · rw [k.pc,pc,BitVec.add_assoc]
    rfl

#print axioms steady_pair
#print axioms steady_prefix
#print axioms key_move
#print axioms point_move

end Crypto.BlsFastAggregateVerifyCached.ARM64.Publish
