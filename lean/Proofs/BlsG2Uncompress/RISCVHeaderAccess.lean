import Proofs.BlsG2Uncompress.RISCVCallerMemory
import Proofs.BlsG2Uncompress.RISCVInvalidInfinityHeader

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (DataGrants Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def callerBytes (s : CPU) : Input := ARM64.readMemoryBytes s.mem (s.reg 10#5)

theorem capture_carries_access (s : CPU) (a : Access) (granted : a.permitted s.mem = true) :
    a.permitted (execute capture s).mem = true :=
  Crypto.AES128CTR.RISCV64.run_permitted_after capture s a granted

theorem header_restore_access {s cursor : CPU} (h : CallerMemory s)
    (sp : cursor.reg 2#5 = s.reg 2#5 - 512#64)
    (same : cursor.mem = (execute capture s).mem) :
    ∀ slot ∈ frameSlots, (Access.read (cursor.reg 2#5 + savedOffset 400 slot) .double).permitted cursor.mem = true := by
  intro slot member
  rw [sp, same]
  exact capture_carries_access s _ (caller_restore_grants h slot member)

theorem compressed_cursor {s : CPU} :
    (afterCompressed (entryLoaded s)).reg 2#5 = s.reg 2#5 - 512#64 ∧
      (afterCompressed (entryLoaded s)).mem = (execute capture s).mem := by
  have facts := route_header .compressed (entryLoaded s)
  exact ⟨facts.stack.trans (entry_facts s).stack, facts.memory.trans (entry_facts s).memory⟩

theorem infinity_cursor {s : CPU} :
    (afterInfinityHeader (entryLoaded s)).reg 2#5 = s.reg 2#5 - 512#64 ∧
      (afterInfinityHeader (entryLoaded s)).mem = (execute capture s).mem := by
  have f := route_header .infinityHeader (afterInfinity (entryLoaded s))
  have i := route_header .infinity (afterCompressed (entryLoaded s))
  exact ⟨f.stack.trans (i.stack.trans compressed_cursor.1), f.memory.trans (i.memory.trans compressed_cursor.2)⟩

theorem infinity_tail_cursor {s : CPU} :
    (infinityAfterTail (entryLoaded s)).reg 2#5 = s.reg 2#5 - 512#64 ∧
      (infinityAfterTail (entryLoaded s)).mem = (execute capture s).mem := by
  exact ⟨(infinity_after_tail_registers (entryLoaded s)).1.trans (entry_facts s).stack,
    (returned_effect false (infinityAfterTail (entryLoaded s))).2.2.symm.trans (invalid_tail_memory s)⟩

theorem caller_scan_grants {s : CPU} (h : CallerMemory s) :
    DataGrants tailScan (afterInfinityHeader (entryLoaded s)) := by
  apply scan_grants
  intro a ha
  rw [scan_operands] at ha
  have source := dispatch_input s
  have grantAt (w : Width) (off : Nat) (fits : off + w.bytes ≤ 96) (aligned : off % w.bytes = 0) :
      (Access.read ((afterInfinityHeader (entryLoaded s)).reg 9#5 + BitVec.ofNat 64 off) w).permitted
        (afterInfinityHeader (entryLoaded s)).mem = true := by
    rw [source.1, source.2]
    apply capture_carries_access
    apply read_region s.mem _ h.inputValid h.readInput w off fits _ aligned
    have a8 := h.inputAlign
    change (s.reg 10#5).toNat % w.bytes = 0
    cases w <;> simp only [Width.bytes] <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grantAt .word 0 (by decide) (by decide)
  · exact grantAt .word 4 (by decide) (by decide)
  · exact grantAt .double 8 (by decide) (by decide)
  · exact grantAt .double 16 (by decide) (by decide)
  · exact grantAt .double 24 (by decide) (by decide)
  · exact grantAt .double 32 (by decide) (by decide)
  · exact grantAt .double 40 (by decide) (by decide)
  · exact grantAt .double 48 (by decide) (by decide)
  · exact grantAt .double 56 (by decide) (by decide)
  · exact grantAt .double 64 (by decide) (by decide)
  · exact grantAt .double 72 (by decide) (by decide)
  · exact grantAt .double 80 (by decide) (by decide)
  · exact grantAt .double 88 (by decide) (by decide)

theorem caller_invalid_compressed {s : CPU} (h : CallerMemory s)
    (flags : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 128#64 = 0#64) :
    InvalidCompressedAccess s := by
  have entry := caller_entry_access h
  exact ⟨entry.stackWrite, entry.headerRead, header_restore_access h compressed_cursor.1 compressed_cursor.2,
    entry.savedValid, by simpa only [BitVec.add_zero] using entry.inputOutside 0 (by decide), flags⟩

theorem caller_invalid_infinity {s : CPU} (h : CallerMemory s)
    (compressed : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 128#64 ≠ 0#64)
    (infinity : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 64#64 ≠ 0#64)
    (different : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 ≠ 192#64) :
    InvalidInfinityHeaderAccess s := by
  have entry := caller_entry_access h
  exact ⟨entry.stackWrite, entry.headerRead, header_restore_access h infinity_cursor.1 infinity_cursor.2,
    entry.savedValid, by simpa only [BitVec.add_zero] using entry.inputOutside 0 (by decide),
    compressed, infinity, different⟩

theorem caller_invalid_tail {s : CPU} (h : CallerMemory s) (head : s.mem.read8 (s.reg 10#5) = 0xc0#8)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 ≠ true) :
    InvalidEntryAccess s := by
  have entry := caller_entry_access h
  exact ⟨entry.stackWrite, entry.headerRead, caller_scan_grants h, header_restore_access h infinity_tail_cursor.1 infinity_tail_cursor.2,
    entry.savedValid, entry.inputOutside, head, tail⟩

#print axioms capture_carries_access
#print axioms header_restore_access
#print axioms compressed_cursor
#print axioms infinity_cursor
#print axioms infinity_tail_cursor
#print axioms caller_scan_grants
#print axioms caller_invalid_compressed
#print axioms caller_invalid_infinity
#print axioms caller_invalid_tail

end Crypto.BlsG2Uncompress.RISCV64
