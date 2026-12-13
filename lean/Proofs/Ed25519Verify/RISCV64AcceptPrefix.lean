import Proofs.Ed25519Verify.RISCV64ReduceStage
import Proofs.Ed25519Verify.RISCV64ScalarStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.Hash.RISCV64 (fullFrame digestRegion)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_hash_prefix_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 152#64) (pcR : r.pc = base + 152#64)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 208#64 ∧ outR.pc = base + 208#64 ∧
      outL.reg 28#5 = l.reg 28#5 ∧ outR.reg 28#5 = r.reg 28#5 ∧
      PrefixCopied s outL ∧ PrefixCopied t outR ∧ ev.length = 16 ∧
      (∀ p, (workScope s scopeL).protected p →
        ¬(regionSlice (rootFrame s) 1760 32).Contains p →
        ¬(regionSlice (rootFrame s) 1792 32).Contains p → outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p →
        ¬(regionSlice (rootFrame t) 1760 32).Contains p →
        ¬(regionSlice (rootFrame t) 1792 32).Contains p → outR.mem.cells p = r.mem.cells p) := by
  obtain ⟨_, nextL, midL, outL, cursorL, _, locL, midPC_L, endPC_L, tableL, bytesL, frameL⟩ :=
    left.copyHashPrefix pcL boardL
  obtain ⟨_, nextR, midR, outR, cursorR, _, locR, midPC_R, endPC_R, tableR, bytesR, frameR⟩ :=
    right.copyHashPrefix pcR boardR
  have matchCopy {u v : CPU} (lu : Locals s u) (lv : Locals t v) (pc : u.pc = v.pc) (block : CopyBlock) :=
    copy_trace block pc (by rw [lu.1, lv.1, same.decode.stack])
      (lu.2.1.trans (same.decode.key.trans lv.2.1.symm))
      (lu.2.2.2.1.trans (same.signature.trans lv.2.2.2.1.symm))
  rw [← matchCopy left.locals right.locals (pcL.trans pcR.symm) .r,
    ← matchCopy locL locR (midPC_L.trans midPC_R.symm) .a] at cursorR
  rw [List.append_assoc] at cursorL cursorR
  refine ⟨_, nextL, nextR, outL, outR, cursorL, cursorR, endPC_L, endPC_R,
    tableL, tableR, bytesL, bytesR, ?_, frameL, frameR⟩
  rw [List.length_append, observePolyCode_length, observePolyCode_length]
  decide +kernel

theorem dispatch_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (stage : Stage) (pcL : l.pc = base + BitVec.ofNat 64 stage.start)
    (pcR : r.pc = base + BitVec.ofNat 64 stage.start)
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      Dispatch stage base l outL ∧ Dispatch stage base r outR ∧
      (∀ p, (workScope s scopeL).protected p → outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, (workScope t scopeR).protected p → outR.mem.cells p = r.mem.cells p) ∧ ev.length ≤ 7 := by
  obtain ⟨nextL, outL, curL, argsL, cellsL, count⟩ := left.dispatch stage pcL boardL
  obtain ⟨nextR, outR, curR, argsR, cellsR, _⟩ := right.dispatch stage pcR boardR
  rw [← stage_public stage (pcL.trans pcR.symm)] at curR
  exact ⟨_, nextL, nextR, outL, outR, curL, curR, argsL, argsR, cellsL, cellsR, count⟩

end Crypto.Ed25519.Verify.RISCV64
