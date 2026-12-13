import Proofs.Ed25519PointEncode.ARM64ByteWords
import Proofs.Ed25519Verify.RISCV64WorkReturn
import Proofs.Ed25519Verify.RISCV64CopyRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment observed)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte read64_byte)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem field_byte (s : CPU) (p : Addr) (i : Fin 32) :
    (fieldAt s p)[i.val] = UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val)) :=
  Crypto.Ed25519.PointEncode.ARM64.readWords_byte s.mem p i

theorem copy_preserves {scope env tick m s events next out}
    (block : CopyBlock) (run : Progress scope env tick m s events next out)
    (obs : events = observePolyCode block.code s)
    (dst : WriteArea scope s ⟨block.copy.to s, 32⟩)
    {p : Addr} (holds : scope.protected p) (away : ¬(⟨block.copy.to s, 32⟩ : Region).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply run.ran.keepsCell holds
  intro e seen a used w
  rw [obs] at seen
  have hit := writeInData seen used w
  rw [copyData] at hit
  obtain ⟨i, index, access⟩ := List.mem_flatMap.mp hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at access
  rcases access with rfl | rfl
  · cases w
  · obtain ⟨j, width, addr⟩ := w
    change j < 8 at width
    change p = block.copy.to s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j at addr
    apply away
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ dst.ram.noWrap (8 * i + j)
      (by change _ < 32; have := List.mem_range.mp index; omega)

theorem copy_field {scope : BorrowScope} (block : CopyBlock) (s out : CPU)
    (dst : WriteArea scope s ⟨block.copy.to s, 32⟩)
    (memory : ∀ p, scope.protected p → out.mem.read8 p =
      (writeWords s.mem (block.copy.to s) (block.copy.word s) 4).read8 p) :
    fieldAt out (block.copy.to s) = fieldAt s (block.copy.from s) := by
  apply Vector.ext
  intro j hj
  let i : Fin 32 := ⟨j, hj⟩
  rw [field_byte out _ i, field_byte s _ i]
  have place := caller_region_contains_offset _ dst.ram.noWrap j hj
  rw [memory _ (.inr (dst.owns _ place))]
  let lane := j / 8
  let byte : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have pack : 8 * lane + byte.val = j := by dsimp [lane, byte]; omega
  have byteEq := writeWords_byte s.mem (block.copy.to s) (block.copy.word s) 4 lane byte
    (by dsimp [lane]; omega) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, pack] at byteEq
  rw [byteEq]
  congr 1
  rw [Copy32.word, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, pack]

theorem copy_trace {s t : CPU} (b : CopyBlock)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (key : s.reg 8#5 = t.reg 8#5)
    (sig : s.reg 18#5 = t.reg 18#5) :
    observePolyCode b.code s = observePolyCode b.code t := by
  have flow : PublicFlow [0,2,8,18] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact sp
    · exact key
    · exact sig
  apply observed flow
  cases b <;> decide +kernel

theorem WorkCursor.copy {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (block : CopyBlock) (pc : s.pc = base + BitVec.ofNat 64 block.start)
    (board : ScalarBoard now)
    (src : ReadArea (workScope root scope) s ⟨block.copy.from s, 32⟩)
    (dst : WriteArea (workScope root scope) s ⟨block.copy.to s, 32⟩)
    (srcAlign : (block.copy.from s).toNat % 8 = 0) (dstAlign : (block.copy.to s).toNat % 8 = 0)
    (apart : (⟨block.copy.to s, 32⟩ : Region).Disjoint ⟨block.copy.from s, 32⟩) :
    ∃ next out,
      WorkCursor q env tick m begin (ev ++ observePolyCode block.code s) next out ∧
      out.pc = s.pc + block.width ∧ out.reg 28#5 = s.reg 28#5 ∧
      fieldAt out (block.copy.to s) = fieldAt s (block.copy.from s) ∧
      (∀ p, (workScope root scope).protected p → ¬(⟨block.copy.to s, 32⟩ : Region).Contains p →
        out.mem.cells p = s.mem.cells p) ∧
      (observePolyCode block.code s).length = 8 := by
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, step, pc', regs, memory⟩ := copy_run block c.wrapper q.holdsWorkText pc even
    src dst srcAlign dstAlign apart env (tick + ev.length) now board c.run.state
  have current : Locals root out := by
    obtain ⟨sp, key, msg, sig, flag⟩ := c.locals
    exact ⟨(regs 2 (by decide)).trans sp, (regs 8 (by decide)).trans key, (regs 9 (by decide)).trans msg,
      (regs 18 (by decide)).trans sig, (regs 19 (by decide)).trans flag⟩
  have platform : KeepsPlatform s out := fun r h => by rcases h with rfl | rfl <;> exact regs _ (by decide)
  exact ⟨next, out, c.advance step current platform, pc', regs _ (by decide), copy_field block s out dst memory,
    fun _ p h => copy_preserves block step rfl dst p h,
    by rw [observePolyCode_length]; cases block <;> decide +kernel⟩

end Crypto.Ed25519.Verify.RISCV64
