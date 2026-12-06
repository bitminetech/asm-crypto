import Proofs.SHA512OneShot.RISCV64FinalClearSail
import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateText

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (Op execute execute_grants dataEvents aligned_add)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure ClearMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 310 s
  pc : s.pc = base + 110#64
  even : s.pc.toNat % 2 = 0
  start : s.reg 5#5 = 0#64
  limit : s.reg 6#5 = 112#64
  aligned : (s.reg 18#5).toNat % 8 = 0
  ram : RAMWindow (s.reg 18#5) 112
  write : ∀ j < 14, s.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 (8 * j)) 8 = true

private theorem clearAccess (s : CPU) :
    dataEvents clearWord s = [.write (s.reg 18#5 + s.reg 5#5) .double] := by
  simp (config := {decide := true}) [clearWord, dataEvents, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_comm]

private theorem prefixWrite (s : CPU) (n : Nat) (p : Addr) :
    (clearPrefix s n).mem.canWrite p 8 = s.mem.canWrite p 8 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_grants clearWord (clearPrefix s n) p 8).1.trans ih

set_option maxRecDepth 8192 in
private def clearWord_fromText {base : Addr} {s : CPU} (m : ClearMemory base s) (j : Fin 14)
    (text : CallerText image base 310 (clearPrefix s j.val)) :
    SegmentAccess clearWordImage clearWord (clearPrefix s j.val) (clearPrefix s (j.val+1)) := by
  let before := clearPrefix s j.val
  have point := clearPrefix_effect s m.start m.limit j.val (Nat.le_of_lt j.isLt)
  have pc : before.pc = s.pc := by
    rw [show before.pc = _ from point.cursor, if_neg (Nat.ne_of_lt j.isLt), BitVec.add_zero]
  have ar : before.reg 18#5 = s.reg 18#5 := point.regs _ (by decide) (by decide)
  have rewritten : dataEvents clearWord before = [.write (s.reg 18#5 + BitVec.ofNat 64 (8*j.val)) .double] := by
    rw [clearAccess, ar, point.index]
  have grants (a : Access) (present : a ∈ dataEvents clearWord before) :
      a.permitted before.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [rewritten, List.mem_singleton] at present
    subst a
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    have offset : (BitVec.ofNat 64 (8*j.val)).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨⟨aligned_add _ _ m.aligned offset, ?_⟩, m.ram.offset (k := 8*j.val) (size := 8)
      (by have := j.isLt; omega) (by decide)⟩
    exact (prefixWrite s j.val _).trans (m.write j.val j.isLt)
  have split : image.take 39 ++ clearWordImage ++ image.drop 43 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 39) clearWordImage (image.drop 43)
    clearWord (pc.trans m.pc) ((congrArg (fun p : Addr => p.toNat % 2) pc).trans m.even)
    (by rw [split]; exact text.loaded) 310 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

private theorem clearPrefix_text {base : Addr} {s : CPU} (m : ClearMemory base s) (n : Nat) (fits : n ≤ 14) :
    CallerText image base 310 (clearPrefix s n) := by
  induction n with
  | zero => exact m.text
  | succ n ih =>
    have text := ih (by omega)
    exact text.segment (clearWord_fromText m ⟨n, by omega⟩ text) (by decide +kernel) rfl

def clear_fromMemory {base : Addr} {s : CPU} (m : ClearMemory base s) : ClearPlacement 14 s :=
  ⟨fun i => clearWord_fromText m i (clearPrefix_text m i.val (Nat.le_of_lt i.isLt))⟩

end Crypto.SHA512OneShot.RISCV64
