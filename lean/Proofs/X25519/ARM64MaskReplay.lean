import Proofs.X25519.ARM64SwapMask

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt fragment_replay run_append)

def indexedShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

def maskTail : List Arm64.Instr := selectBit.drop 1 ++ chooseSwap

theorem mask_replay_bytes :
    checkStraightLine image 128 (setupIndex ++ [fetchLimb]) = true ∧
    decodeAt image 140 = some indexedShift ∧ checkStraightLine image 144 maskTail = true := by
  decide +kernel

theorem indexedShift_effect (s : Arm64.State) :
    execute indexedShift s = (s.writeReg64 .x10
      (s.readReg64 .x10 >>> ((s.readReg64 .x21).toNat % 64))).advancePC := rfl

theorem exact_fetch {base : BitVec 64} {s : Arm64.State} {off : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt image off = some op) :
    (image base).fetch s.pc = some op := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [offset]
  exact decoded

set_option maxRecDepth 8192 in
theorem mask_replay {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + 128) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) (scalar : Nat) (i : Fin 255) (previous : Bool)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (old : s.readReg64 .x22 = BitVec.ofNat 64 previous.toNat)
    (readable : s.mem.canRead (limbAddress s i.val) 8 = true)
    (source : s.mem.read64 (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    ∃ first last,
      Replay (image base) s (setupIndex ++ [fetchLimb]) first (runDecoded (setupIndex ++ [fetchLimb]) s) ∧
      Replay (image base) (runDecoded (setupIndex ++ [fetchLimb]) s) (indexedShift :: maskTail)
        last (runDecoded swapMaskCode s) := by
  let pre := runDecoded setupIndex s
  let limb := execute fetchLimb pre
  let shifted := execute indexedShift limb
  have prefixEq : runDecoded (setupIndex ++ [fetchLimb]) s = limb := by rw [run_append]; rfl
  obtain ⟨_, _, _, _, _, mem, status, position⟩ := setupIndex_effect s
  have load := fetchLimb_effect pre _ (effective_address s counter) (mem.symm ▸ readable)
  have limbLive : limb.status = .Running := by unfold limb; rw [load]; exact status.trans live
  have limbMem : limb.mem = s.mem := by unfold limb; rw [load]; exact mem
  have limbPC : limb.pc = base + 140 := by
    unfold limb
    rw [load, pc_advance]
    change pre.pc + 4 = _
    rw [show pre.pc = s.pc + 8 from position, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have shiftedPC : shifted.pc = base + 144 := by
    unfold shifted
    rw [indexedShift_effect, pc_advance]
    change limb.pc + 4 = _
    rw [limbPC, BitVec.add_assoc]
    rfl
  have shiftedMem : shifted.mem = s.mem := by unfold shifted; rw [indexedShift_effect]; exact limbMem
  have suffix : runDecoded maskTail shifted = runDecoded swapMaskCode s := by
    simp only [swapMaskCode, run_append]
    rfl
  have finalLive := (swapMask_effect s scalar i previous counter old readable source).2.2.2.2.2.1.trans live
  obtain ⟨leftTrace, left⟩ := fragment_replay mask_replay_bytes.1 pc loaded (prefixEq.symm ▸ limbLive)
  obtain ⟨rightTrace, right⟩ := fragment_replay mask_replay_bytes.2.2 shiftedPC
    (shiftedMem.symm ▸ loaded) (suffix.symm ▸ finalLive)
  have opcode := exact_fetch limbPC (by decide : 140 < 2 ^ 64) mask_replay_bytes.2.1
  refine ⟨leftTrace, instructionObservation indexedShift limb :: rightTrace, left, ?_⟩
  rw [prefixEq, ← suffix]
  exact .step limbLive opcode (loaded_fetch_of_fetch (limbMem.symm ▸ loaded) opcode) right

end Crypto.X25519.Ladder.ARM64
