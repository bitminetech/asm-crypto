import Proofs.BlsG2Uncompress.RISCVInfinityAccess
import Proofs.BlsG2Uncompress.RISCVRejectPair
import Proofs.BlsG2Uncompress.InfinityFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsG2Double (readPoint)

structure OneLiteral (base : Addr) (s : CPU) : Prop extends OneArea base s where
  stack : (callerStack s).Disjoint (oneRegion base)
  words : (readWords s.mem (oneRegion base).base).bytes =
    EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus)

theorem infinity_pair_result {base : Addr} {s : CPU} (h : CallerMemory s) (image : OneLiteral base s)
    (writable : OutputWritable s)
    (head : s.mem.read8 (s.reg 10#5) = 0xc0#8)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 = true)
    (pc : (infinityAfterTail (entryLoaded s)).pc = base + 0xac#64) :
    SerialResult s (infinityReturned (infinityAfterTail (entryLoaded s))) := by
  let u := infinityAfterTail (entryLoaded s)
  have origin : u.reg 18#5 = s.reg 11#5 :=
    (infinity_after_tail_registers (entryLoaded s)).2.trans (entry_facts s).output
  have literal : (readWords u.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes =
      EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) := by
    change (readWords u.mem (oneRegion base).base).bytes = _
    rw [infinity_tail_cursor.2]
    have words : readWords (execute capture s).mem (oneRegion base).base =
        readWords s.mem (oneRegion base).base := by
      apply Crypto.BlsFp12Conjugate.words_agree _ _ (image.valid)
      intro p contains
      apply capture_preserves_outside s p (saved_region_valid h)
      intro hit
      exact image.stack _ ⟨saved_in_caller_stack h _ hit, contains⟩
    rw [words, image.words]
  have valid := caller_infinity_permissions h image.toOneArea writable pc
  have ref := infinity_return_matches_reference base (callerBytes s) u pc valid.1.stores
    (by rw [caller_header, head]; rfl) tail literal image.valid
    (by rw [origin]; exact h.outputValid)
    (by rw [origin]; exact fun p hit => image.disjoint p ⟨hit.2, hit.1⟩)
  rw [origin] at ref
  exact result_accept ref.1 ref.2 valid.2

attribute [local irreducible] execute infinityAfterTail entryLoaded in
theorem infinity_serial_abi {base : Addr} {s : CPU} (h : CallerMemory s) (image : OneLiteral base s)
    (writable : OutputWritable s) (pc : (infinityAfterTail (entryLoaded s)).pc = base + 0xac#64) :
    SerialABI s (infinityReturned (infinityAfterTail (entryLoaded s))) := by
  let u := infinityAfterTail (entryLoaded s)
  have valid := caller_infinity_permissions h image.toOneArea writable pc
  have stored := store_effect u pc valid.1.stores
  have output : u.reg 18#5 = s.reg 11#5 :=
    (infinity_after_tail_registers (entryLoaded s)).2.trans (entry_facts s).output
  have sp : (infinityJumped u).reg 2#5 = s.reg 2#5 - 512#64 :=
    (infinity_jump_stack _).trans (stored.stack.trans (infinity_tail_cursor (s := s)).1)
  refine serial_abi_of_slots h (restored_slots true (infinityJumped u) sp) ?_
  intro p hit
  have apart : ¬(callerOutput s).Contains p := fun atOutput =>
    h.stackOutput p ⟨saved_in_caller_stack h p hit, atOutput⟩
  change (infinityReturned u).mem.cells p = _
  rw [(infinity_return_memory u).1, stored.memory, output, infinity_stores_outside _ _ _ _ h.outputValid apart,
    infinity_tail_cursor.2]

theorem infinity_paired {base : Addr} {a b : CPU} (pcS : a.pc = base) (pcT : b.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] a b) (bytes : callerBytes a = callerBytes b)
    (memA : CallerMemory a) (memB : CallerMemory b)
    (codeA : CodeLoadedAt base a) (codeB : CodeLoadedAt base b)
    (grantsA : CodeGrants riscvInstructions base a) (grantsB : CodeGrants riscvInstructions base b)
    (imgA : OneLiteral base a) (imgB : OneLiteral base b)
    (writeA : OutputWritable a) (writeB : OutputWritable b)
    (headA : a.mem.read8 (a.reg 10#5) = 0xc0#8)
    (tailA : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes a)) 1 = true) :
    ∃ events left right, events.length ≤ 1300 ∧ Replay base a events left ∧
      Replay base b events right ∧ SerialResult a left ∧ SerialResult b right ∧
      SerialABI a left ∧ SerialABI b right := by
  let u := infinityAfterTail (entryLoaded a)
  let v := infinityAfterTail (entryLoaded b)
  have headB := (caller_header_eq bytes).symm.trans headA
  have tailB : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes b)) 1 = true := by rw [← bytes]; exact tailA
  have initialA := caller_entry_access memA
  have initialB := caller_entry_access memB
  have entryWire (x : CPU) (access : EntryAccess x) (h : x.mem.read8 (x.reg 10#5) = 0xc0#8) :
      (entryLoaded x).reg 19#5 = 192#64 := by
    rw [entry_header_of_input x access.savedValid (by simpa only [BitVec.add_zero] using access.inputOutside 0 (by decide)), h]
    rfl
  have wireA := entryWire a initialA headA
  have wireB := entryWire b initialB headB
  have pcA : a.pc = base := pcS
  have pcB : b.pc = base := pcT
  obtain ⟨first, firstLen, frontA, frontB⟩ := entry_paired a b pcS pcT (same.regs 2#5 (by decide)) (same.regs 10#5 (by decide)) codeA codeB grantsA grantsB
    initialA.stackWrite initialB.stackWrite initialA.headerRead initialB.headerRead
  obtain ⟨codeA', grantsA'⟩ := frontA.keeps_code codeA grantsA
  obtain ⟨codeB', grantsB'⟩ := frontB.keeps_code codeB grantsB
  obtain ⟨second, secondLen, middleA, middleB, posA, posB⟩ := infinity_scan_branch_paired (entryLoaded a) (entryLoaded b)
    ((entry_facts a).pc.trans (congrArg (· + 0x24#64) pcA))
    ((entry_facts b).pc.trans (congrArg (· + 0x24#64) pcB))
    (wireA.trans wireB.symm) wireA (by rw [(entry_facts a).input, (entry_facts b).input]; exact (same.regs 10#5 (by decide)))
    codeA' codeB' grantsA' grantsB' (caller_scan_grants memA) (caller_scan_grants memB)
    (dispatch_zero_of_input a initialA.savedValid initialA.inputOutside tailA)
    (dispatch_zero_of_input b initialB.savedValid initialB.inputOutside tailB)
  obtain ⟨codeA'', grantsA''⟩ := middleA.keeps_code codeA' grantsA'
  obtain ⟨codeB'', grantsB''⟩ := middleB.keeps_code codeB' grantsB'
  have permA := (caller_infinity_permissions memA imgA.toOneArea writeA posA).1
  have permB := (caller_infinity_permissions memB imgB.toOneArea writeB posB).1
  have flow : PublicFlow [0#5, 2#5, 18#5] u v := by
    refine ⟨posA.trans posB.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [(infinity_tail_cursor (s := a)).1, (infinity_tail_cursor (s := b)).1]
      exact congrArg (· - 512#64) (same.regs 2#5 (by decide))
    · rw [(infinity_after_tail_registers (entryLoaded a)).2, (infinity_after_tail_registers (entryLoaded b)).2,
        (entry_facts a).output, (entry_facts b).output]
      exact (same.regs 11#5 (by decide))
  obtain ⟨last, lastLen, backA, backB, _, _⟩ := infinity_stores_return_paired u v posA posB codeA'' codeB'' grantsA'' grantsB''
    flow permA.stores permB.stores permA.reads permB.reads
  have resultA := infinity_pair_result memA imgA writeA headA tailA posA
  have resultB := infinity_pair_result memB imgB writeB headB tailB posB
  exact ⟨(first ++ second) ++ last, _, _, by simp only [List.length_append]; omega,
    (frontA.append middleA).append backA, (frontB.append middleB).append backB, resultA, resultB,
    infinity_serial_abi memA imgA writeA posA, infinity_serial_abi memB imgB writeB posB⟩

#print axioms infinity_pair_result
#print axioms infinity_serial_abi
#print axioms infinity_paired

end Crypto.BlsG2Uncompress.RISCV64
