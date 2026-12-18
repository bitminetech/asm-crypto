import Proofs.BlsG2Decode.RISCVScope
import Proofs.BlsG1Uncompress.RISCVCallerImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.BlsG2Uncompress.RISCV64 (callerStack proofView scope Invocation WrapperImage
  OneLiteral CallerLayout callerBytes)
open Crypto.BlsG1Uncompress.RISCV64 (view_read_byte view_write_byte)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {base : Addr}

structure ParserReady (base : Addr) (s t : CPU) : Prop extends ParserPosition s t where
  pc : t.pc = parserBase base
  returnPC : t.reg 1#5 = base + 38#64
  same : ∀ p, (scopeAt base s).shared p → t.mem.cells p = s.mem.cells p
  read : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true
  write : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true

/-- The fixed images, literals and field-operation layouts are supplied for
    every CPU with this placement, irrespective of initial stack contents. -/
structure ParserTables (base : Addr) (s : CPU) : Prop where
  wrapper : ∀ t, ParserReady base s t → WrapperImage (parserBase base) (proofView (parserBase base) t)
  one : ∀ t, ParserReady base s t → OneLiteral (parserBase base) (proofView (parserBase base) t)
  layout : ∀ t, ParserReady base s t → Nonempty (CallerLayout (parserBase base) (proofView (parserBase base) t))

theorem parser_encoding (res : Resources base s) (h : ParserReady base s t) :
    callerBytes t = callerBytes s := by
  ext i hi
  have hit := caller_region_contains_offset (callerInput s) res.memory.inputValid i hi
  unfold callerBytes BlsG2Uncompress.ARM64.readMemoryBytes
  simp only [Vector.getElem_ofFn, h.input]
  exact congrArg (fun x => (UInt8.ofBitVec x).toNat)
    (read8_of_cell _ (h.same _ (.inr (.inr (.inr hit)))))

theorem parser_stack_alignment (res : Resources base s) (h : t.reg 2 = s.reg 2 - 416#64) :
    3488 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat % 16 = 0 := by
  have room : 3904 ≤ (s.reg 2).toNat := res.memory.room
  have even : (s.reg 2).toNat % 16 = 0 := res.memory.stackAlign
  rw [h, BitVec.toNat_sub_of_le (by change 416 ≤ (s.reg 2).toNat; omega)]
  change 3488 ≤ (s.reg 2).toNat - 416 ∧ ((s.reg 2).toNat - 416) % 16 = 0
  omega

theorem parser_invocation (res : Resources base s) (tables : ParserTables base s)
    (h : ParserReady base s t) : ∃ c : Invocation (parserBase base), c.cpu = t := by
  have valid := full_stack_valid res.memory
  have input : callerInput t = callerInput s := by simp only [callerInput, h.input]
  have stack := h.toParserPosition.frame
  have point := h.toParserPosition.point
  have align := parser_stack_alignment res h.stack
  have inside p (hit : (callerStack t).Contains p) : (fullStack s).Contains p :=
    Core.riscv.inside _ valid .parser p (stack ▸ hit)
  have dest p (hit : (callerOutput t).Contains p) : (fullStack s).Contains p := by
    rw [point] at hit
    exact Core.riscv.inside _ valid .point p hit
  have src (p : Addr) (hit : (callerInput t).Contains p) : t.mem.canRead p 1 = true := by
    rw [input] at hit
    have same := h.same p (.inr (.inr (.inr hit)))
    apply Eq.trans _ (res.memory.readInput p hit)
    apply Crypto.ARM64.Imported.canRead_cells_eq
    intro j bound
    have zero : j = 0 := by omega
    simpa [zero] using same
  obtain ⟨layout⟩ := tables.layout t h
  refine ⟨{
    cpu := t, entry := h.pc, returnAligned := ?_, separated := ?_
    memory := ⟨Nat.le_trans (by decide : 1936 ≤ 3488) align.1, align.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    output := ?_, wrapper := tables.wrapper t h, aligned := ?_, one := tables.one t h, layout := layout }, rfl⟩
  · rw [h.returnPC, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have even := res.aligned
    change (base.toNat + 38) % 2 = 0
    omega
  · exact fun p own shared => res.separated p (.inl (parser_region h.toParserPosition valid p own))
      (parser_shared h.toParserPosition p shared)
  · exact h.input ▸ res.memory.inputAlign
  · change (t.reg 11#5).toNat % 8 = 0
    rw [h.scratch]
    exact Geometry.aligned .riscv _ (by have := res.memory.stackAlign; omega) res.memory.room 3488 (by decide) (by decide)
  · exact (show (callerInput t).Valid by rw [input]; exact res.memory.inputValid)
  · change (callerOutput t).Valid
    rw [point]
    exact Core.riscv.slot_valid _ valid .point
  · exact fun p pair => res.memory.stackInput p ⟨inside p pair.1, input ▸ (show (callerInput t).Contains p from pair.2)⟩
  · change (callerStack t).Disjoint (callerOutput t)
    rw [stack, point]
    exact Core.riscv.separate _ valid .parser .point (by decide)
  · exact fun p pair => res.memory.stackInput p ⟨dest p pair.1, input ▸ (show (callerInput t).Contains p from pair.2)⟩
  · exact fun p hit => view_read_byte (sc := scope (parserBase base) t) (.inl (.inl hit)) (src p hit)
  · exact fun p hit => view_read_byte (sc := scope (parserBase base) t) (.inr (.inl hit)) (h.read p (inside p hit))
  · exact fun p hit => view_write_byte (sc := scope (parserBase base) t) (.inl hit) (h.write p (inside p hit))
  · exact fun p hit => view_write_byte (sc := scope (parserBase base) t) (.inr hit) (h.write p (dest p hit))
  · unfold parserBase
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have even := res.aligned
    have off : (BitVec.ofInt 64 (-560)).toNat = 18446744073709551056 := by decide
    rw [off]
    omega

#print axioms parser_encoding
#print axioms parser_stack_alignment
#print axioms parser_invocation

end Crypto.BlsG2Decode.RISCV64
