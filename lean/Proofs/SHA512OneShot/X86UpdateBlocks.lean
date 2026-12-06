import Proofs.SHA512OneShot.X86UpdateControl
import Proofs.SHA512OneShot.X86CompressorResult

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.SHA512Block.X86_64 (updateNoBlocksCode updateCopyArgsCode updateCopyArgs_effect inputHash digestWordAddress hashAddress)

def updateGate (s : Cpu) := run updateNoBlocksCode s
def enterFullCall (s : Cpu) := step updateBlockCall (run updateFullArguments (updateGate s))
def afterFullBlocks (s : Cpu) (blocks : List Block) :=
  if blocks.isEmpty then updateGate s else runCompressor blocks.length (enterFullCall s)
def updateTailEntry (s : Cpu) (blocks : List Block) := run updateCopyArgsCode (afterFullBlocks s blocks)

def readContext (s : Cpu) (p : Val) : State := inputHash {s with regs := s.regs.set .rdi p}

theorem readContext_word (s : Cpu) (p : Val) (i : Fin 8) :
    (readContext s p).words.get i = s.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

private theorem inputHash_word (s : Cpu) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

structure UpdateBlocksInput (s : Cpu) (blocks : List Block) : Prop where
  live : s.ms = none
  count : s.regs.get .r12 >>> 7 = BitVec.ofNat 64 blocks.length
  fits : blocks.length < 2^64
  skip : s.regs.get .r12 >>> 7 = 0#64 → canonical (s.rip + 30#64) = true
  canonicalCall : blocks ≠ [] → canonical (s.rip + 370#64) = true
  compression : blocks ≠ [] → CompressorInput (enterFullCall s) blocks
  stackAway : ∀ i < 64, 8 ≤ (s.regs.get .rbx + BitVec.ofNat 64 i - (s.regs.get .rsp - 8#64)).toNat

structure UpdateBlocksResult (s out : Cpu) (blocks : List Block) : Prop where
  pc : out.rip = s.rip + 30#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  context : out.regs.get .rbx = s.regs.get .rbx
  length : out.regs.get .r12 = s.regs.get .r12
  source : out.regs.get .rbp = s.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7)
  digest : readContext out (s.regs.get .rbx) =
    blocks.foldl (fun state block => compress block state) (readContext s (s.regs.get .rbx))
  live : out.ms = none
  outside : ∀ p, (blocks ≠ [] → 704 ≤ (p - (s.regs.get .rsp - 704#64)).toNat) →
    64 ≤ (p - s.regs.get .rbx).toNat → out.mem.read p = s.mem.read p

private theorem readContext_memory {s t : Cpu} {p : Val} (same : s.mem = t.mem) :
    readContext s p = readContext t p := by
  apply stateWords_injective
  apply Vector.ext
  intro i h
  change (readContext s p).words.get ⟨i, h⟩ = (readContext t p).words.get ⟨i, h⟩
  rw [readContext_word, readContext_word, same]

set_option maxRecDepth 8192 in
theorem updateBlocks_result (s : Cpu) (blocks : List Block) (ready : UpdateBlocksInput s blocks) :
    UpdateBlocksResult s (afterFullBlocks s blocks) blocks := by
  let g := updateGate s
  have gate := updateBlockGate_effect s ready.live ready.skip
  by_cases empty : blocks = []
  · subst blocks
    change UpdateBlocksResult s g []
    have zero : s.regs.get .r12 >>> 7 = 0#64 := ready.count
    refine ⟨?_, gate.stack, gate.state, gate.length, ?_, readContext_memory gate.memory, gate.live, ?_⟩
    · rw [show g.rip = _ from gate.pc, if_pos zero]
    · change g.regs.get .rbp = s.regs.get .rbp + 0#64
      rw [BitVec.add_zero]
      exact gate.source
    · intro p _ _
      rw [show g.mem = _ from gate.memory]
  · have someBlocks : blocks.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    have nonzero : s.regs.get .r12 >>> 7 ≠ 0#64 := by
      rw [ready.count]
      intro eq
      have len := congrArg BitVec.toNat eq
      change blocks.length % 2^64 = 0 at len
      rw [Nat.mod_eq_of_lt ready.fits] at len
      exact empty (List.length_eq_zero_iff.mp len)
    let dest := enterFullCall s
    let out := runCompressor blocks.length dest
    have gatePC : g.rip = s.rip + 9#64 := gate.pc.trans (by rw [if_neg nonzero])
    have called := fullCall_effect g gate.live (by
      rw [gatePC, BitVec.add_assoc]
      exact ready.canonicalCall empty)
    have frame := runCompressor_result dest blocks (ready.compression empty)
    have callMem : dest.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 30#64) := by
      rw [show dest.mem = _ from called.memory, show g.mem = _ from gate.memory,
        show g.regs.get .rsp = _ from gate.stack, gatePC, BitVec.add_assoc]
      rfl
    have stack : dest.regs.get .rsp = s.regs.get .rsp - 8#64 := called.stack.trans (congrArg (· - 8#64) gate.stack)
    have dst : hashAddress dest = s.regs.get .rbx := called.hash.trans gate.state
    have before : inputHash dest = readContext s (s.regs.get .rbx) := by
      apply stateWords_injective
      apply Vector.ext
      intro i hi
      let w : Fin 8 := ⟨i, hi⟩
      change (inputHash dest).words.get w = (readContext s (s.regs.get .rbx)).words.get w
      rw [inputHash_word, readContext_word, dst, callMem, byteView_read64, byteView_read64, Crypto.X86_64.byteView_write64]
      apply read64_eq_of_cells
      intro j
      apply write64_cells_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ready.stackAway _ (by have := w.isLt; have := j.isLt; omega)
    have bottom : Crypto.Poly1305.X86_64.callerStack dest 648#64 = s.regs.get .rsp - 704#64 := by
      rw [Crypto.Poly1305.X86_64.callerStack, stack, BitVec.sub_sub, BitVec.sub_sub]
      rfl
    rw [afterFullBlocks, someBlocks]
    change UpdateBlocksResult s out blocks
    refine ⟨?_, ?_, (frame.saved 0).trans (called.context.trans gate.state),
      (frame.saved 2).trans (called.bytes.trans gate.length), ?_, ?_, frame.live, ?_⟩
    · rw [show out.rip = _ from frame.cursor, callMem, stack, read64_write64]
    · rw [show out.regs.get .rsp = _ from frame.stack, stack, BitVec.sub_add_cancel]
    · have baseIndex : out.regs.get .rbp = dest.regs.get .rbp := frame.saved 1
      rw [baseIndex, show dest.regs.get .rbp = _ from called.nextInput,
        show g.regs.get .rbp = _ from gate.source, show g.regs.get .rdx = _ from gate.count, ready.count]
    · apply stateWords_injective
      apply Vector.ext
      intro i hi
      let w : Fin 8 := ⟨i, hi⟩
      change (readContext out (s.regs.get .rbx)).words.get w = _
      rw [readContext_word, ← dst, frame.digest, before, dst]
      rfl
    · intro p apart hash
      have region := apart empty
      have savePos : s.regs.get .rsp - 8#64 = s.regs.get .rsp - 704#64 + BitVec.ofNat 64 696 := by
        rw [show 704#64 = 8#64 + 696#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
      rw [show out.mem.read p = _ from frame.outside p (by rw [bottom]; exact (by decide : 696 ≤ 704).trans region)
        (by rw [dst]; exact hash), callMem, store64_outside]
      rw [savePos]
      exact Crypto.SHA512OneShot.frameOffset _ _ 696 704 8 (by decide) (by decide) region

end Crypto.SHA512OneShot.X86_64
