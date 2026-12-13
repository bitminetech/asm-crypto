import Proofs.KzgShiftVals.X86Fragments
import Proofs.BlsG1Neg.X86CopyMemory

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def copyPair (s : Cpu) (src dst : Val) (len : Nat) : Cpu :=
  let word := s.readMem128 src
  ((s.setXmm .x0 word).writeMem128 dst word).setRip (s.rip + BitVec.ofNat 64 len)

def pairsCopied (r : GPR) (len : Nat) (s : Cpu) : Cpu :=
  let lo := copyPair s (s.regs.get .rsp + 32#64) (s.regs.get r) (6 + len)
  copyPair lo (s.regs.get .rsp + 48#64) (s.regs.get r + 16#64) (6 + (len + 1))

theorem pairs_effect (r : GPR) (len : Nat) (s : Cpu) (live : s.ms = none) :
    execute (copyLimbPairs r len) s = pairsCopied r len s := by
  simp (config := {decide := true}) [copyLimbPairs, pairsCopied, copyPair, execute, step, Cpu.stopped, live,
    Op.lockIllegal, VMovKind.aligned, Ea.addr, Ea.offset, Cpu.setXmm, Cpu.setRip, Cpu.getXmm,
    Cpu.writeMem128, Cpu.writeMem, Cpu.getReg, BitVec.add_assoc, BitVec.ofNat_add]

private theorem split_low (lo hi : BitVec 64) :
    (((hi.setWidth 128) <<< 64) ||| lo.setWidth 128).setWidth 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i fit
  simp [fit]

private theorem split_high (lo hi : BitVec 64) :
    ((((hi.setWidth 128) <<< 64) ||| lo.setWidth 128) >>> 64).setWidth 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i fit
  have range : 64 + i < 128 := by omega
  have atLeast : ¬64 + i < 64 := by omega
  have back : 64 + i - 64 = i := by omega
  have zero : lo.getLsbD (64 + i) = false := BitVec.getLsbD_of_ge lo (64 + i) (by omega)
  simp [fit, range, atLeast, back, zero]

private theorem copy_pair_memory (s : Cpu) (src dst : Val) (len : Nat) :
    (copyPair s src dst len).mem =
      (s.mem.writeSize .q dst (s.mem.readSize .q src)).writeSize .q (dst + 8#64)
        (s.mem.readSize .q (src + 8#64)) := by
  simp only [copyPair, Cpu.readMem128, Cpu.writeMem128, split_low, split_high]
  rfl

open Crypto.X86_64 (byteView_write64 byteView_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

private theorem word_unchanged (m : Mem) (src dst : Val) (i j : Nat)
    (iFit : i + 8 ≤ 32) (jFit : j + 8 ≤ 32)
    (srcValid : (copyRegion src 4).Valid) (dstValid : (copyRegion dst 4).Valid)
    (sep : (copyRegion src 4).Disjoint (copyRegion dst 4)) (word : Val) :
    (m.writeSize .q (dst + BitVec.ofNat 64 j) word).readSize .q (src + BitVec.ofNat 64 i) =
      m.readSize .q (src + BitVec.ofNat 64 i) := by
  apply Mem.readN_congr _ _ _ 8
  intro lane laneFit
  rw [← byteView_read, byteView_write64, Crypto.ARM64.Imported.read8_write64_outside_ne]
  · rfl
  · intro k atWrite
    have source := caller_region_contains_offset (copyRegion src 4) srcValid (i + lane) (by
      change i + lane < 32
      omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at source
    have target := caller_region_contains_offset (copyRegion dst 4) dstValid (j + k.val) (by
      have := k.isLt
      change j + k.val < 32
      omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at target
    change (copyRegion dst 4).Contains (dst + BitVec.ofNat 64 j + BitVec.ofNat 64 k.val) at target
    rw [← atWrite] at target
    exact sep _ ⟨source, target⟩

private theorem copy_four (m : Mem) (src dst : Val)
    (srcValid : (copyRegion src 4).Valid) (dstValid : (copyRegion dst 4).Valid)
    (sep : (copyRegion src 4).Disjoint (copyRegion dst 4)) :
    let lo := (m.writeSize .q dst (m.readSize .q src)).writeSize .q (dst + 8#64) (m.readSize .q (src + 8#64))
    (lo.writeSize .q (dst + 16#64) (lo.readSize .q (src + 16#64))).writeSize .q
      (dst + 24#64) (lo.readSize .q (src + 24#64)) = copiedMemory 4 m src dst := by
  let first := m.writeSize .q dst (m.readSize .q src)
  let lo := first.writeSize .q (dst + 8#64) (m.readSize .q (src + 8#64))
  have unchanged (m : Mem) (i j : Nat) (left : i + 8 ≤ 32) (right : j + 8 ≤ 32) (word : Val) :=
    word_unchanged m src dst i j left right srcValid dstValid sep word
  have w8 : first.readSize .q (src + 8#64) = m.readSize .q (src + 8#64) := by
    simpa only [first, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      unchanged m 8 0 (by decide) (by decide) (m.readSize .q src)
  change (lo.writeSize .q (dst + 16#64) (lo.readSize .q (src + 16#64))).writeSize .q
    (dst + 24#64) (lo.readSize .q (src + 24#64)) = _
  rw [copiedMemory]
  change _ = copiedMemory 3 first (src + 8#64) (dst + 8#64)
  rw [copiedMemory, w8]
  change _ = copiedMemory 2 lo (src + 8#64 + 8#64) (dst + 8#64 + 8#64)
  rw [BitVec.add_assoc, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 from rfl, copiedMemory]
  let hi := lo.writeSize .q (dst + 16#64) (lo.readSize .q (src + 16#64))
  change hi.writeSize .q (dst + 24#64) (lo.readSize .q (src + 24#64)) =
    copiedMemory 1 hi (src + 16#64 + 8#64) (dst + 16#64 + 8#64)
  rw [BitVec.add_assoc, BitVec.add_assoc, show 16#64 + 8#64 = 24#64 from rfl, copiedMemory]
  have w24 : hi.readSize .q (src + 24#64) = lo.readSize .q (src + 24#64) :=
    unchanged lo 24 16 (by decide) (by decide) _
  rw [w24]
  rfl

private theorem pairs_raw_memory (r : GPR) (len : Nat) (s : Cpu)
    (srcValid : (copyRegion (s.regs.get .rsp + 32#64) 4).Valid)
    (dstValid : (copyRegion (s.regs.get r) 4).Valid)
    (sep : (copyRegion (s.regs.get .rsp + 32#64) 4).Disjoint (copyRegion (s.regs.get r) 4)) :
    (pairsCopied r len s).mem =
      copiedMemory 4 s.mem (s.regs.get .rsp + 32#64) (s.regs.get r) := by
  let src := s.regs.get .rsp + 32#64
  let dst := s.regs.get r
  have source16 : s.regs.get .rsp + 48#64 = src + 16#64 := by dsimp only [src]; rw [BitVec.add_assoc]; rfl
  have source24 : (src + 16#64) + 8#64 = src + 24#64 := by rw [BitVec.add_assoc]; rfl
  have dest24 : (dst + 16#64) + 8#64 = dst + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [pairsCopied, copy_pair_memory, source16, source24, dest24, copy_pair_memory]
  exact copy_four s.mem src dst srcValid dstValid sep

theorem pairs_memory (r : GPR) (len : Nat) (s : Cpu)
    (srcValid : (copyRegion (s.regs.get .rsp + 32#64) 4).Valid)
    (dstValid : (copyRegion (s.regs.get r) 4).Valid)
    (sep : (copyRegion (s.regs.get .rsp + 32#64) 4).Disjoint (copyRegion (s.regs.get r) 4)) :
    byteView (pairsCopied r len s).mem =
      writeWords (byteView s.mem) (s.regs.get r)
        (fun i => (byteView s.mem).read64 (s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (8 * i))) 4 := by
  rw [pairs_raw_memory r len s srcValid dstValid sep]
  exact copied_words_memory 4 s.mem _ _ srcValid dstValid sep

open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (DataAccess)

def pairLoad (sourceOffset : Val) : Instr := ⟨.vload .dqu .x0 {base := some .rsp, disp := sourceOffset}, 6⟩
def pairStore (r : GPR) (targetOffset : Val) (len : Nat) : Instr :=
  ⟨.vstore .dqu {base := some r, disp := targetOffset} .x0, len⟩

private theorem pair_load_effect (s : Cpu) (sourceOffset : Val) (live : s.ms = none) :
    step (pairLoad sourceOffset) s =
      (s.setXmm .x0 (s.readMem128 (s.regs.get .rsp + sourceOffset))).setRip (s.rip + 6#64) := by
  simp [pairLoad, step, Cpu.stopped, live, Op.lockIllegal, VMovKind.aligned, Ea.addr, Ea.offset, Cpu.getReg]

private theorem pair_steps (r : GPR) (sourceOffset targetOffset : Val) (len : Nat) (s : Cpu) (live : s.ms = none) :
    step (pairStore r targetOffset len) (step (pairLoad sourceOffset) s) =
      copyPair s (s.regs.get .rsp + sourceOffset) (s.regs.get r + targetOffset) (6 + len) := by
  rw [pair_load_effect s sourceOffset live]
  simp (config := {decide := true}) [pairStore, copyPair, step, Cpu.stopped, live, Op.lockIllegal,
    VMovKind.aligned, Ea.addr, Ea.offset, Cpu.setXmm, Cpu.setRip, Cpu.getXmm, Cpu.writeMem128,
    Cpu.writeMem, Cpu.getReg, BitVec.ofNat_add, BitVec.add_assoc]

private def pairEvents (r : GPR) (sourceOffset targetOffset : Val) (len : Nat) (s : Cpu) : List Event :=
  [(s.rip, pairLoad sourceOffset, [⟨false, s.regs.get .rsp + sourceOffset, 16⟩]),
   (s.rip + 6#64, pairStore r targetOffset len, [⟨true, s.regs.get r + targetOffset, 16⟩])]

private theorem pair_replay {base : Val} {authority : Authority} (r : GPR) (sourceOffset targetOffset : Val)
    (len : Nat) {s : Cpu} {off : Nat}
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (parsedLoad : decodeAt wrapperDecoder x86Instructions off = some (pairLoad sourceOffset))
    (parsedStore : decodeAt wrapperDecoder x86Instructions (off + 6) = some (pairStore r targetOffset len))
    (span : off + 6 + len ≤ byteLength x86Instructions)
    (read : DataPermitted authority ⟨false, s.regs.get .rsp + sourceOffset, 16⟩)
    (write : DataPermitted authority ⟨true, s.regs.get r + targetOffset, 16⟩) :
    LinkedReplay base authority s (pairEvents r sourceOffset targetOffset len s)
      (copyPair s (s.regs.get .rsp + sourceOffset) (s.regs.get r + targetOffset) (6 + len)) := by
  let t := step (pairLoad sourceOffset) s
  have effect : t = _ := pair_load_effect s sourceOffset live
  have active : t.ms = none := (congrArg Cpu.ms effect).trans live
  have atStore : t.rip = base + BitVec.ofNat 64 (off + 6) := by
    rw [show t.rip = s.rip + 6#64 from congrArg Cpu.rip effect, BitVec.ofNat_add, pc, BitVec.add_assoc]
  have loadForm : LinkedForm s .wrapper (pairLoad sourceOffset) [⟨false, s.regs.get .rsp + sourceOffset, 16⟩] := by
    simpa only [pairLoad, Ea.addr, Ea.offset, Cpu.getReg, Bool.false_eq_true, if_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using
      (LinkedForm.load (s := s) ({base := some .rsp, disp := sourceOffset} : Ea) 6 rfl)
  have storeForm : LinkedForm t .wrapper (pairStore r targetOffset len) [⟨true, s.regs.get r + targetOffset, 16⟩] := by
    have reg : t.regs = s.regs := by rw [effect]; rfl
    simpa only [pairStore, Ea.addr, Ea.offset, Cpu.getReg, Bool.false_eq_true, if_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, reg] using
      (LinkedForm.store (s := t) ({base := some r, disp := targetOffset} : Ea) len rfl)
  have a := wrapper_step image rights pc live parsedLoad
    (by change off + 6 ≤ _; omega) loadForm (by
      intro access found
      rcases List.mem_singleton.mp found with rfl
      exact read)
  have b := wrapper_step (a.keeps_code rights image) rights atStore active parsedStore span storeForm (by
    intro access found
    rcases List.mem_singleton.mp found with rfl
    exact write)
  have raw := a.append b
  rw [pair_steps r sourceOffset targetOffset len s live] at raw
  simpa only [pairEvents, List.singleton_append, show (step (pairLoad sourceOffset) s).rip = s.rip + 6#64 from congrArg Cpu.rip effect] using raw

def pairsEvents (r : GPR) (len : Nat) (s : Cpu) : List Event :=
  pairEvents r 32 0 len s ++
    pairEvents r 48 16 (len + 1) (copyPair s (s.regs.get .rsp + 32) (s.regs.get r) (6 + len))

theorem pairs_replay {base : Val} {authority : Authority} (r : GPR) (len : Nat) {s : Cpu} {off : Nat}
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : s.ms = none)
    (loads : decodeAt wrapperDecoder x86Instructions off = some (pairLoad 32) ∧
      decodeAt wrapperDecoder x86Instructions (off + 6 + len) = some (pairLoad 48))
    (stores : decodeAt wrapperDecoder x86Instructions (off + 6) = some (pairStore r 0 len) ∧
      decodeAt wrapperDecoder x86Instructions ((off + 6 + len) + 6) = some (pairStore r 16 (len + 1)))
    (span : off + 6 + len + 6 + (len + 1) ≤ byteLength x86Instructions)
    (read : ∀ k ∈ ([32, 48] : List Val), DataPermitted authority ⟨false, s.regs.get .rsp + k, 16⟩)
    (write : ∀ k ∈ ([0, 16] : List Val), DataPermitted authority ⟨true, s.regs.get r + k, 16⟩) :
    LinkedReplay base authority s (pairsEvents r len s) (pairsCopied r len s) := by
  have a := pair_replay r 32 0 len image rights pc live loads.1 stores.1 (by omega)
    (read 32 (by simp)) (write 0 (by simp))
  have aZero := BitVec.add_zero (s.regs.get r)
  rw [show (0 : Val) = 0#64 from rfl, aZero] at a
  let t := copyPair s (s.regs.get .rsp + 32) (s.regs.get r) (6 + len)
  have tpc : t.rip = base + BitVec.ofNat 64 (off + 6 + len) := by
    change s.rip + BitVec.ofNat 64 (6 + len) = _
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have secondImage : loaded x86Instructions base t := a.keeps_code rights image
  have tLive : t.ms = none := live
  have secondRead : DataPermitted authority ⟨false, t.regs.get .rsp + 48#64, 16⟩ := read 48 (by simp)
  have secondWrite : DataPermitted authority ⟨true, t.regs.get r + 16#64, 16⟩ := write 16 (by simp)
  have b := pair_replay r 48 16 (len + 1) secondImage rights tpc tLive loads.2 stores.2 span
    secondRead secondWrite
  exact a.append b

theorem pairs_public (r : GPR) (len : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dest : s.regs.get r = t.regs.get r) :
    pairsEvents r len s = pairsEvents r len t := by
  simp only [pairsEvents, pairEvents, copyPair, Cpu.setRip, Cpu.writeMem128_regs, Cpu.setXmm,
    pc, stack, dest]

end Crypto.Kzg.ShiftVals.X86_64
