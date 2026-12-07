import Proofs.SHA512Blocks.RISCV64OrdinaryLengthStores

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)
private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

structure OrdinaryLengthReverseMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 174#64
  even : s.pc.toNat % 2 = 0
  index : s.reg 7#5 = 0#64
  slots : RAMWindow (s.reg 28#5) 16
  read : ∀ j < 16, s.mem.canRead (s.reg 28#5 + BitVec.ofNat 64 j) 1 = true
  write : ∀ j < 16, s.mem.canWrite (s.reg 28#5 + BitVec.ofNat 64 j) 1 = true

private def swapEvents (a b : Addr) : List Access :=
  [.read a .byte, .read b .byte, .write a .byte, .write b .byte]

private theorem swapData (s : CPU) (off : Addr) :
    dataEvents (lengthSwapBytes off) s = swapEvents (s.reg 29#5 + off) (s.reg 30#5 + off) := by
  simp (config := {decide := true}) [lengthSwapBytes, swapEvents, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.write, CPU.reg]

set_option maxRecDepth 8192 in
private theorem reverseEvents (s : CPU) :
    dataEvents lengthReverseCycle s =
      let a := s.reg 28#5 + s.reg 7#5
      let b := 7#64 - s.reg 7#5 + s.reg 28#5
      swapEvents a b ++ swapEvents (a + 8#64) (b + 8#64) := by
  let arg := execute lengthReverseAddresses s
  let high := execute (lengthSwapBytes 0#64) arg
  have address := addresses_effect s
  have left : high.reg 29#5 = arg.reg 29#5 := execute_keeps_register (lengthSwapBytes 0#64) arg 29#5 rfl
  have right : high.reg 30#5 = arg.reg 30#5 := execute_keeps_register (lengthSwapBytes 0#64) arg 30#5 rfl
  have shape : lengthReverseCycle = lengthReverseAddresses ++
    (lengthSwapBytes 0#64 ++ (lengthSwapBytes 8#64 ++ lengthReverseLatch)) := rfl
  rw [shape, dataEvents_append, show dataEvents lengthReverseAddresses s = [] from rfl, List.nil_append]
  change dataEvents (lengthSwapBytes 0#64 ++ (lengthSwapBytes 8#64 ++ lengthReverseLatch)) arg = _
  rw [dataEvents_append, swapData, BitVec.add_zero, BitVec.add_zero]
  change swapEvents (arg.reg 29#5) (arg.reg 30#5) ++ dataEvents (lengthSwapBytes 8#64 ++ lengthReverseLatch) high = _
  rw [dataEvents_append, swapData, show dataEvents lengthReverseLatch (execute (lengthSwapBytes 8#64) high) = [] from rfl,
    List.append_nil, left, right, show arg.reg 29#5 = _ from address.1, show arg.reg 30#5 = _ from address.2.1]

private theorem reverseRights (s : CPU) (n : Nat) (p : Addr) :
    (runLengthReverse s n).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (runLengthReverse s n).mem.canRead p 1 = true) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    have step := execute_grants lengthReverseCycle (runLengthReverse s n) p 1
    exact ⟨step.1.trans ih.1, fun h => step.2 (ih.2 h)⟩

set_option maxRecDepth 8192 in
private theorem reverseCycle_fromText {base : Addr} {s : CPU} (entry : OrdinaryLengthReverseMemory base s)
    (n : Nat) (fit : n < 4) (text : CallerText image base imageBytes (runLengthReverse s n)) :
    Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse s n) := by
  let mid := runLengthReverse s n
  have view := lengthReverse_effect s entry.index n (by omega)
  have same : mid.pc = s.pc := by rw [show mid.pc = _ from view.pc, if_pos fit, BitVec.add_zero]
  have j : mid.reg 7#5 = BitVec.ofNat 64 n := view.index
  have ptr : mid.reg 28#5 = s.reg 28#5 := view.pointer
  have complement : 7#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (7 - n) :=
    (show ∀ i : Fin 4, 7#64 - BitVec.ofNat 64 i.val = BitVec.ofNat 64 (7 - i.val) by decide +kernel) ⟨n, fit⟩
  have split : image.take 59 ++ lengthReverseCycleImage ++ image.drop 74 = image := by decide +kernel
  have readAt (o : Nat) (small : o < 16) :
      (Access.read (s.reg 28#5 + BitVec.ofNat 64 o) .byte).permitted mid.mem = true ∧
        RAMWindow (s.reg 28#5 + BitVec.ofNat 64 o) 1 := by
    refine ⟨?_, entry.slots.offset (k := o) (size := 1) (by omega) (by decide)⟩
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using
      (reverseRights s n _).2 (entry.read o small)
  have writeAt (o : Nat) (small : o < 16) :
      (Access.write (s.reg 28#5 + BitVec.ofNat 64 o) .byte).permitted mid.mem = true ∧
        RAMWindow (s.reg 28#5 + BitVec.ofNat 64 o) 1 := by
    refine ⟨?_, entry.slots.offset (k := o) (size := 1) (by omega) (by decide)⟩
    have here : mid.mem.canWrite (s.reg 28#5 + BitVec.ofNat 64 o) 1 = true :=
      (reverseRights s n _).1.trans (entry.write o small)
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using here
  have covers (a : Access) (h : a ∈ dataEvents lengthReverseCycle mid) :
      a.permitted mid.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [reverseEvents] at h
    dsimp only at h
    rw [j, ptr, complement, BitVec.add_comm (BitVec.ofNat 64 (7 - n)), BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
    simp only [swapEvents, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact readAt n (by omega)
    · exact readAt (7 - n) (by omega)
    · exact writeAt n (by omega)
    · exact writeAt (7 - n) (by omega)
    · exact readAt (n + 8) (by omega)
    · exact readAt (7 - n + 8) (by omega)
    · exact writeAt (n + 8) (by omega)
    · exact writeAt (7 - n + 8) (by omega)
  exact segmentFromLoadedText base (image.take 59) lengthReverseCycleImage (image.drop 74)
    lengthReverseCycle (same.trans entry.pc) ((congrArg (fun p : Addr => p.toNat % 2) same).trans entry.even)
    (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (covers a h).1) (fun a h => (covers a h).2)

set_option maxRecDepth 8192 in
theorem ordinaryLengthReverse_keepsText {base : Addr} {s : CPU} (entry : OrdinaryLengthReverseMemory base s)
    (n : Nat) (fit : n ≤ 4) : CallerText image base imageBytes (runLengthReverse s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    exact before.segment (reverseCycle_fromText entry n (by omega) before) (by decide +kernel) rfl

theorem ordinaryLengthReverse_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryLengthReverseMemory base s) :
    ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse s i.val) :=
  fun i => reverseCycle_fromText entry i.val i.isLt (ordinaryLengthReverse_keepsText entry i.val (by have := i.isLt; omega))

end Crypto.SHA512Blocks.RISCV64.Caller
