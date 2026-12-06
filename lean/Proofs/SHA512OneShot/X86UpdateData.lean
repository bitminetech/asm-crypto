import Proofs.SHA512OneShot.X86UpdateBlocks
import Proofs.SHA512OneShot.X86TailCopy
import Reference.SHA512PaddingLayout

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Block compress)
open Crypto.Reference.SHA512Digest (tailCount stateWords_injective)
open Crypto.SHA512Block.X86_64 (updateCopyArgsCode updateCopyArgs_effect copyTest_effect)

def updateBody (s : Cpu) (blocks : List Block) :=
  copyDone (updateTailEntry s blocks) ((s.regs.get .r12).toNat % 128)

structure UpdateDataInput (s : Cpu) (blocks : List Block) : Prop where
  compressed : UpdateBlocksInput s blocks
  copyPC : canonical (s.rip + 41#64) = true
  exitPC : canonical (s.rip + 63#64) = true
  tail : ∀ i : Fin ((s.regs.get .r12).toNat % 128),
    let p := s.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val
    (blocks ≠ [] → 704 ≤ (p - (s.regs.get .rsp - 704#64)).toNat) ∧ 64 ≤ (p - s.regs.get .rbx).toNat ∧
      (s.regs.get .r12).toNat % 128 ≤ (p - (s.regs.get .rbx + 72#64)).toNat

structure UpdateBodyResult (s out : Cpu) (blocks : List Block) : Prop where
  cursor : out.rip = s.rip + 63#64
  digest : readContext out (s.regs.get .rbx) =
    blocks.foldl (fun h block => compress block h) (readContext s (s.regs.get .rbx))
  tail : ∀ i : Fin ((s.regs.get .r12).toNat % 128),
    out.mem.read (s.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val)
  outside : ∀ p, (blocks ≠ [] → 704 ≤ (p - (s.regs.get .rsp - 704#64)).toNat) →
    64 ≤ (p - s.regs.get .rbx).toNat → (s.regs.get .r12).toNat % 128 ≤ (p - (s.regs.get .rbx + 72#64)).toNat →
      out.mem.read p = s.mem.read p

private theorem clearOfHash (p : Val) (i j : Fin 8) :
    128 ≤ (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (p + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
  exact (show ∀ i j : Fin 8, 128 ≤ ((BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - 72#64).toNat
    from by decide +kernel) i j

private theorem updateCopyMask (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩ s
    out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Cpu.undefBit,
    Op.lockIllegal, Operand.locked]

private theorem updateArgs_mem (s : Cpu) (live : s.ms = none) : (run updateCopyArgsCode s).mem = s.mem := by
  let moved := step (Crypto.Poly1305.X86_64.move .rcx .r12) s
  let masked := step ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩ moved
  have move := Crypto.Poly1305.X86_64.move_effect s .rcx .r12 live
  have alive : moved.ms = none := by rw [show moved = _ from move]; exact live
  have mask := updateCopyMask moved alive
  change (step ⟨.lea .q .rdi {base := some .rbx, disp := 72#64}, 4⟩ masked).mem = s.mem
  have movedMemory : moved.mem = s.mem := by rw [show moved = _ from move]
  rw [step_lea _ _ _ mask.2 (by rfl)]
  exact mask.1.trans movedMemory

set_option maxRecDepth 8192 in
theorem updateBody_result (s : Cpu) (blocks : List Block) (ready : UpdateDataInput s blocks) :
    UpdateBodyResult s (updateBody s blocks) blocks := by
  let after := afterFullBlocks s blocks
  let entry := updateTailEntry s blocks
  let total := (s.regs.get .r12).toNat % 128
  let out := updateBody s blocks
  have full := updateBlocks_result s blocks ready.compressed
  have args := updateCopyArgs_effect after full.live
  have memory : entry.mem = after.mem := updateArgs_mem after full.live
  have pc : entry.rip = s.rip + 41#64 := by
    rw [show entry.rip = _ from args.pc, show after.rip = _ from full.pc, BitVec.add_assoc]
    rfl
  have source : entry.regs.get .rbp = s.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) :=
    args.source.trans full.source
  have dest : entry.regs.get .rdi = s.regs.get .rbx + 72#64 := args.dest.trans (congrArg (· + 72#64) full.context)
  have fit : total < 128 := Nat.mod_lt _ (by decide)
  have left : entry.regs.get .rcx = BitVec.ofNat 64 total := by
    rw [show entry.regs.get .rcx = _ from args.count, show after.regs.get .r12 = _ from full.length]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat]
    change total = total % 2^64
    exact (Nat.mod_eq_of_lt (by omega : total < 2^64)).symm
  have place : CopyInput entry total := ⟨by omega, args.live, left, by rw [pc]; exact ready.copyPC,
    by rw [pc, BitVec.add_assoc]; exact ready.exitPC, fun j => by rw [source, dest]; exact (ready.tail j).2.2⟩
  have copied := copyDone_bytes entry total place
  let last := copyPrefix entry total
  have core := copyPrefix_effect entry total place total (by omega)
  have done := copyTest_effect last core.live (by rw [show last.rip = _ from core.pc]; exact place.exit)
  have keep (p : Val) (apart : total ≤ (p - entry.regs.get .rdi).toNat) : out.mem.read p = entry.mem.read p := by
    rw [show out.mem = _ from done.memory]
    exact core.preserved p apart
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show out.rip = _ from copied.1, pc, BitVec.add_assoc]
    rfl
  · refine Eq.trans ?_ full.digest
    apply stateWords_injective
    apply Vector.ext
    intro j hj
    let i : Fin 8 := ⟨j, hj⟩
    change (readContext out (s.regs.get .rbx)).words.get i = (readContext after (s.regs.get .rbx)).words.get i
    rw [readContext_word, readContext_word, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    have outside := keep (s.regs.get .rbx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val)
      (by rw [dest]; exact (Nat.le_of_lt fit).trans (clearOfHash _ i k))
    simp only [byteView, Arm64.Memory.ofFn, ← memory, outside]
  · intro i
    have corr := copied.2 i
    rw [dest, source, memory] at corr
    have info := ready.tail i
    exact corr.trans (full.outside _ info.1 info.2.1)
  · intro p c h b
    have kept := keep p (by rw [dest]; exact b)
    rw [memory] at kept
    exact kept.trans (full.outside p c h)

end Crypto.SHA512OneShot.X86_64
