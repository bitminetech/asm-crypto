import Proofs.BlsFpPow.X86StandardProductReplay


namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open Crypto.BlsFpPow.X86_64 (localStack)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)

def ReadSame (m n : Mem) (r : Region) : Prop :=
  ∀ p, r.Contains p → m.read p = n.read p

def OutsideFrame (input : Cpu) (m : Mem) : Prop :=
  ∀ p, ¬(frame input).Contains p → m.read p = input.mem.read p

theorem OutsideFrame.on {s : Cpu} {m : Mem} {r : Region}
    (outside : OutsideFrame s m) (separate : (frame s).Disjoint r) : ReadSame m s.mem r :=
  fun p h => outside p (fun collide => separate p ⟨collide, h⟩)

theorem read_word_eq {m n : Mem} {r : Region} (same : ReadSame m n r)
    (valid : r.Valid) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    m.readSize .q (r.base + BitVec.ofNat 64 off) = n.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside := caller_region_contains_offset _ valid (off + j.val) (by have := j.isLt; omega)
  simp only [byteView, Arm64.Memory.ofFn]
  rw [same _ inside]

theorem read_words_eq {m n : Mem} {r : Region} (same : ReadSame m n r)
    (valid : r.Valid) (fits : 48 ≤ r.bytes) :
    Crypto.BlsFpMul.X86_64.StandardCall.readLimbs m r.base = Crypto.BlsFpMul.X86_64.StandardCall.readLimbs n r.base := by
  have limb (i : Fin 6) := read_word_eq same valid (8 * i.val) (by have := i.isLt; omega)
  have first := limb 0
  rw [show BitVec.ofNat 64 (8 * (0 : Fin 6).val) = 0#64 from rfl, BitVec.add_zero] at first
  have second : m.readSize .q (r.base + 8#64) = n.readSize .q (r.base + 8#64) := limb 1
  have third : m.readSize .q (r.base + 16#64) = n.readSize .q (r.base + 16#64) := limb 2
  have fourth : m.readSize .q (r.base + 24#64) = n.readSize .q (r.base + 24#64) := limb 3
  have fifth : m.readSize .q (r.base + 32#64) = n.readSize .q (r.base + 32#64) := limb 4
  have sixth : m.readSize .q (r.base + 40#64) = n.readSize .q (r.base + 40#64) := limb 5
  unfold Crypto.BlsFpMul.X86_64.StandardCall.readLimbs
  rw [first, second, third, fourth, fifth, sixth]

theorem read_outside_write (m : Mem) (p address : Val) (v : Val)
    (outside : 8 ≤ (p - address).toNat) : (m.writeSize .q address v).read p = m.read p := by
  rw [← byteView_read (m.writeSize .q address v) p, ← byteView_read m p, byteView_write64]
  exact read8_of_cell p (write64_cells_outside (byteView m) address p v outside)

theorem child_return_in_multiplicationFrame {base : Val} (c : Invocation false base) {p : Val}
    (inside : (childReturn c.cpu).Contains p) : (multiplicationFrame c.cpu).Contains p := by
  have subset := regionSlice_inside (multiplicationFrame c.cpu) 56 8 (child_stack_valid c)
    (by change 56 + 8 ≤ 64; decide) p
  exact subset (by simpa [childReturn, multiplicationFrame, Crypto.HMACSHA256.regionSlice] using inside)

theorem call_keeps_region {base : Val} (c : Invocation false base) (site : Site) {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) {r : Region}
    (separate : (childReturn c.cpu).Disjoint r) :
    ReadSame (entryState false base site s).mem s.mem r := by
  intro p inside
  have link : innerStack s = (childReturn c.cpu).base :=
    (call_restores_address false site base s).2.symm.trans (nested_stack (accelerated := false) site stack)
  change (s.mem.writeSize .q (innerStack s) _).read p = _
  rw [link]
  exact read_outside_write _ _ _ _
    (caller_outside_delta _ (child_return_valid c) _ (fun collide => separate p ⟨collide, inside⟩))

theorem child_reads_slot {base : Val} (c : Invocation false base) (site : Site) {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) (i : Slot) :
    Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (entryState false base site s).mem (slot c.cpu i).base =
      Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem (slot c.cpu i).base := by
  apply read_words_eq (call_keeps_region c site stack ?_) (slot_valid c i) (by change 48 ≤ 48; decide)
  exact fun p h => child_stack_slot c i p ⟨child_return_in_multiplicationFrame c h.1, h.2⟩

theorem call_pool {base : Val} (c : Invocation false base) (site : Site) {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) (external : OutsideFrame c.cpu s.mem) :
    ReadSame (entryState false base site s).mem c.cpu.mem (poolArea false base) := by
  have separate : (childReturn c.cpu).Disjoint (poolArea false base) :=
    fun p h => c.stackPool p ⟨child_link_in_frame c h.1, h.2⟩
  intro p inside
  exact (call_keeps_region c site stack separate p inside).trans (external.on c.stackPool p inside)

theorem product_operands {base : Val} (c : Invocation false base) (site : Site) {s : Cpu} (d x y : Slot)
    (live : s.ms = none) (stack : s.regs.get .rsp = localStack c.cpu)
    (dst : s.regs.get .rdx = (slot c.cpu d).base)
    (lhs : s.regs.get .rdi = (slot c.cpu x).base)
    (rhs : s.regs.get .rsi = (slot c.cpu y).base)
    (outside : OutsideFrame c.cpu s.mem)
    (reduced : (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem (slot c.cpu y).base).value < Crypto.BlsFpNeg.modulus) :
    ProductOperands c site s d x y := by
  have pool := call_pool c site stack outside
  have same := read_words_eq pool c.constants.extent (by change 48 ≤ 56; decide)
  refine ⟨live, stack, dst, lhs, rhs, ?_, ?_, ?_⟩
  · exact same.trans c.poolMatch
  · have same := read_word_eq pool c.constants.extent 48 (by change 48 + 8 ≤ 56; decide)
    have constant (a : Cpu) : Crypto.BlsFpMul.X86_64.StandardCall.constantWord a (calleeBase false base) 48 =
        a.mem.readSize .q ((poolArea false base).base + 48#64) := by
      simp [Crypto.BlsFpMul.X86_64.StandardCall.constantWord, poolArea, Crypto.BlsFpMul.X86_64.StandardCall.poolRegion,
        BitVec.ofNat_add, BitVec.add_assoc]
    rw [constant, same, ← constant]
    exact c.inverseMatch
  · rw [child_reads_slot c site stack]
    exact reduced

theorem ProductResult.slot_value {base : Val} {c : Invocation false base} {site : Site} {s t : Cpu} {answer : Words}
    (r : ProductResult base site s t answer) {d x y : Slot}
    (args : ProductOperands c site s d x y) :
    answer.value = referenceValue
      (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem (slot c.cpu x).base).value
      (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem (slot c.cpu y).base).value := by
  rw [r.value, args.left, args.right, child_reads_slot c site args.stack, child_reads_slot c site args.stack]

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
