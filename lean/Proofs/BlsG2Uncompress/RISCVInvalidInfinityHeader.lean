import Proofs.BlsG2Uncompress.RISCVInvalidCompressed

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def invalidInfinityHeaderReturned (s : CPU) : CPU := returned false (afterInfinityHeader s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_infinity_header_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (compressed : s.reg 19#5 &&& 128#64 ≠ 0#64)
    (infinity : s.reg 19#5 &&& 64#64 ≠ 0#64)
    (bad : s.reg 19#5 ≠ 192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read ((afterInfinityHeader s).reg 2#5 + savedOffset 400 slot) .double).permitted (afterInfinityHeader s).mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read ((afterInfinityHeader t).reg 2#5 + savedOffset 400 slot) .double).permitted (afterInfinityHeader t).mem = true) :
    ∃ events, events.length ≤ 400 ∧ Replay base s events (invalidInfinityHeaderReturned s) ∧ Replay base t events (invalidInfinityHeaderReturned t) ∧
      (invalidInfinityHeaderReturned s).reg 10#5 = 10#64 ∧ (invalidInfinityHeaderReturned t).reg 10#5 = 10#64 := by
  have header := same.regs 19#5 (by decide)
  have takeC (u : CPU) (h : u.reg 19#5 = s.reg 19#5) : ¬ HeaderTest.compressed.taken (u.reg 19#5) := by
    simpa [HeaderTest.taken, h] using compressed
  have takeI (u : CPU) (h : u.reg 19#5 = s.reg 19#5) : ¬ HeaderTest.infinity.taken (u.reg 19#5) := by
    simpa [HeaderTest.taken, h] using infinity
  obtain ⟨a, aLen, runA, runB, _⟩ := header_paired .compressed s t pcS pcT header imageS imageT entryS entryT
  obtain ⟨is, es⟩ := runA.keeps_code imageS entryS
  obtain ⟨it, et⟩ := runB.keeps_code imageT entryT
  have h1s : (afterCompressed s).reg 19#5 = s.reg 19#5 := (route_header .compressed s).header
  have h1t : (afterCompressed t).reg 19#5 = s.reg 19#5 := (route_header .compressed t).header.trans header.symm
  have p1s : (afterCompressed s).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code s).pc = _
    rw [(route_header .compressed s).pc, if_neg (takeC s rfl), pcS, BitVec.add_assoc]; rfl
  have p1t : (afterCompressed t).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code t).pc = _
    rw [(route_header .compressed t).pc, if_neg (takeC t header.symm), pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, bs, bt, _⟩ := header_paired .infinity _ _ p1s p1t (h1s.trans h1t.symm) is it es et
  obtain ⟨js, fs⟩ := bs.keeps_code is es
  obtain ⟨jt, ft⟩ := bt.keeps_code it et
  have h2s : (afterInfinity s).reg 19#5 = s.reg 19#5 := (route_header .infinity (afterCompressed s)).header.trans h1s
  have h2t : (afterInfinity t).reg 19#5 = s.reg 19#5 := (route_header .infinity (afterCompressed t)).header.trans h1t
  have p2s : (afterInfinity s).pc = base + 0x34#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed s)).pc = _
    rw [(route_header .infinity (afterCompressed s)).pc, if_neg (takeI _ h1s), p1s, BitVec.add_assoc]; rfl
  have p2t : (afterInfinity t).pc = base + 0x34#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed t)).pc = _
    rw [(route_header .infinity (afterCompressed t)).pc, if_neg (takeI _ h1t), p1t, BitVec.add_assoc]; rfl
  obtain ⟨c, cLen, cs, ct, _⟩ := header_paired .infinityHeader _ _ p2s p2t (h2s.trans h2t.symm) js jt fs ft
  obtain ⟨ks, gs⟩ := cs.keeps_code js fs
  obtain ⟨kt, gt⟩ := ct.keeps_code jt ft
  have p3s : (afterInfinityHeader s).pc = base + 0x20e#64 := by
    change (execute HeaderTest.infinityHeader.code (afterInfinity s)).pc = _
    rw [(route_header .infinityHeader (afterInfinity s)).pc]
    simp [HeaderTest.taken, HeaderTest.nextOffset, h2s, bad, p2s, BitVec.add_assoc]
  have p3t : (afterInfinityHeader t).pc = base + 0x20e#64 := by
    change (execute HeaderTest.infinityHeader.code (afterInfinity t)).pc = _
    rw [(route_header .infinityHeader (afterInfinity t)).pc]
    simp [HeaderTest.taken, HeaderTest.nextOffset, h2t, bad, p2t, BitVec.add_assoc]
  have keeps (u : CPU) : (afterInfinityHeader u).reg 2#5 = u.reg 2#5 :=
    (route_header .infinityHeader (afterInfinity u)).stack.trans
      ((route_header .infinity (afterCompressed u)).stack.trans (route_header .compressed u).stack)
  have stack : (afterInfinityHeader s).reg 2#5 = (afterInfinityHeader t).reg 2#5 := by
    rw [keeps s, keeps t, same.regs 2#5 (by decide)]
  obtain ⟨d, dLen, ds, dt⟩ := finish_paired false _ _ p3s p3t stack ks kt gs gt readsS readsT
  exact ⟨((a ++ b) ++ c) ++ d, (by simp only [List.length_append]; omega), ((runA.append bs).append cs).append ds,
    ((runB.append bt).append ct).append dt, (returned_effect false _).1, (returned_effect false _).1⟩

structure InvalidInfinityHeaderAccess (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (Crypto.Poly1305.RISCV64.reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  reads : ∀ slot ∈ frameSlots, (Access.read ((afterInfinityHeader (entryLoaded s)).reg 2#5 + savedOffset 400 slot) .double).permitted (afterInfinityHeader (entryLoaded s)).mem = true
  savedValid : (captureSavedRegion s).Valid
  inputOutside : ¬(captureSavedRegion s).Contains (s.reg 10#5)
  compressed : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 128#64 ≠ 0#64
  infinity : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 64#64 ≠ 0#64
  bad : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 ≠ 192#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_infinity_header_entry {base : Addr} (s t : CPU)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (header : s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (accessS : InvalidInfinityHeaderAccess s) (accessT : InvalidInfinityHeaderAccess t) :
    ∃ events, events.length ≤ 600 ∧ Replay base s events (invalidInfinityHeaderReturned (entryLoaded s)) ∧
      Replay base t events (invalidInfinityHeaderReturned (entryLoaded t)) ∧
      (invalidInfinityHeaderReturned (entryLoaded s)).reg 10#5 = 10#64 ∧
      (invalidInfinityHeaderReturned (entryLoaded t)).reg 10#5 = 10#64 := by
  have headers : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5) := by
    rw [capture_read_outside s _ accessS.savedValid accessS.inputOutside,
      capture_read_outside t _ accessT.savedValid accessT.inputOutside, header]
  have h := entry_header_of_input s accessS.savedValid accessS.inputOutside
  obtain ⟨a, aLen, frontS, frontT⟩ := entry_paired s t pcS pcT (same.regs 2#5 (by decide))
    (same.regs 10#5 (by decide)) imageS imageT entryS entryT
    accessS.stackWrite accessT.stackWrite accessS.headerRead accessT.headerRead
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have posS : (entryLoaded s).pc = base + 0x24#64 := by rw [(entry_facts s).pc, pcS]
  have posT : (entryLoaded t).pc = base + 0x24#64 := by rw [(entry_facts t).pc, pcT]
  obtain ⟨b, bLen, backS, backT, statusS, statusT⟩ := invalid_infinity_header_paired _ _ posS posT
    (entry_public s t same headers) (by rw [h]; exact accessS.compressed)
    (by rw [h]; exact accessS.infinity) (by rw [h]; exact accessS.bad)
    is it es et accessS.reads accessT.reads
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, statusS, statusT⟩

theorem invalid_infinity_header_reference (s : CPU) (access : InvalidInfinityHeaderAccess s) :
    Crypto.BlsG2Uncompress.reference
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5)) = none := by
  let input := Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5)
  have head : input[0] = UInt8.ofBitVec (s.mem.read8 (s.reg 10#5)) := by
    simp [input, Crypto.BlsG2Uncompress.ARM64.readMemoryBytes]
  have compressed : input[0] &&& 0x80 ≠ 0 := by
    rw [head]
    exact (wire_compressed _).mp access.compressed
  have infinity : input[0] &&& 0x40 ≠ 0 := by
    rw [head]
    exact fun h => access.infinity ((wire_finite _).mpr h)
  have bad : input[0] ≠ 0xc0 := by
    rw [head]
    exact fun h => access.bad (wire_infinity_header _ h)
  rw [Crypto.BlsG2Uncompress.infinity input compressed infinity]
  simp [bad]

theorem invalid_compressed_memory (s : CPU) :
    (invalidCompressedReturned (entryLoaded s)).mem = (execute capture s).mem :=
  (returned_effect false _).2.2.trans
    ((route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory)

theorem invalid_infinity_header_memory (s : CPU) :
    (invalidInfinityHeaderReturned (entryLoaded s)).mem = (execute capture s).mem :=
  (returned_effect false _).2.2.trans
    ((route_header .infinityHeader (afterInfinity (entryLoaded s))).memory.trans
      ((route_header .infinity (afterCompressed (entryLoaded s))).memory.trans
        ((route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory)))

theorem invalid_compressed_outside (s : CPU) (p : Addr)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains p) :
    (invalidCompressedReturned (entryLoaded s)).mem.cells p = s.mem.cells p := by
  rw [invalid_compressed_memory]
  exact capture_preserves_outside s p valid outside

theorem invalid_infinity_header_outside (s : CPU) (p : Addr)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains p) :
    (invalidInfinityHeaderReturned (entryLoaded s)).mem.cells p = s.mem.cells p := by
  rw [invalid_infinity_header_memory]
  exact capture_preserves_outside s p valid outside

theorem invalid_tail_memory (s : CPU) :
    (invalidTailReturned (entryLoaded s)).mem = (execute capture s).mem := by
  have branch (u : CPU) : (execute [tailBranch] u).mem = u.mem := by
    simp [tailBranch, execute, insn, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
    split <;> rfl
  exact (returned_effect false _).2.2.trans ((branch _).trans
    ((scan_tail (afterInfinityHeader (entryLoaded s))).memory.trans
      ((route_header .infinityHeader (afterInfinity (entryLoaded s))).memory.trans
        ((route_header .infinity (afterCompressed (entryLoaded s))).memory.trans
          ((route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory)))))

theorem invalid_tail_outside (s : CPU) (p : Addr)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains p) :
    (invalidTailReturned (entryLoaded s)).mem.cells p = s.mem.cells p := by
  rw [invalid_tail_memory]
  exact capture_preserves_outside s p valid outside

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem return_restores_capture (s cursor : CPU)
    (memory : cursor.mem = (execute capture s).mem)
    (stack : cursor.reg 2#5 = s.reg 2#5 - 512#64) (i : Fin 13) :
    (returned false cursor).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  have member : Crypto.HMACSHA256.RISCV64.frameSlot i.val ∈ frameSlots := by
    have all : ∀ j : Fin 13, Crypto.HMACSHA256.RISCV64.frameSlot j.val ∈ frameSlots := by decide +kernel
    exact all i
  rw [returned_saved false cursor _ member, Crypto.Poly1305.RISCV64.frameSlotAddress, memory, stack,
    (capture_effect s).memory, Crypto.Poly1305.RISCV64.savedOffset,
    Crypto.HMACSHA256.RISCV64.frameSlot_index i]
  have addr : s.reg 2#5 - 512#64 + BitVec.ofNat 64 (400 + 8 * i.val) =
      Crypto.Poly1305.RISCV64.savedBase s + BitVec.ofNat 64 (8 * i.val) := by
    simp only [Crypto.Poly1305.RISCV64.savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr]
  exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem invalid_compressed_saved (s : CPU) (i : Fin 13) :
    (invalidCompressedReturned (entryLoaded s)).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  apply return_restores_capture
  · exact (route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory
  · exact (route_header .compressed (entryLoaded s)).stack.trans (entry_facts s).stack

theorem invalid_infinity_header_saved (s : CPU) (i : Fin 13) :
    (invalidInfinityHeaderReturned (entryLoaded s)).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  apply return_restores_capture
  · exact (route_header .infinityHeader (afterInfinity (entryLoaded s))).memory.trans
      ((route_header .infinity (afterCompressed (entryLoaded s))).memory.trans
        ((route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory))
  · exact (route_header .infinityHeader (afterInfinity (entryLoaded s))).stack.trans
      ((route_header .infinity (afterCompressed (entryLoaded s))).stack.trans
        ((route_header .compressed (entryLoaded s)).stack.trans (entry_facts s).stack))

theorem invalid_tail_saved (s : CPU) (i : Fin 13) :
    (invalidTailReturned (entryLoaded s)).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  apply return_restores_capture
  · exact ((returned_effect false (infinityAfterTail (entryLoaded s))).2.2).symm.trans (invalid_tail_memory s)
  · exact (infinity_after_tail_registers (entryLoaded s)).1.trans (entry_facts s).stack

theorem return_capture_address_stack (s cursor : CPU)
    (memory : cursor.mem = (execute capture s).mem)
    (stack : cursor.reg 2#5 = s.reg 2#5 - 512#64) :
    (returned false cursor).pc = s.reg 1#5 &&& ~~~(1#64) ∧
      (returned false cursor).reg 2#5 = s.reg 2#5 := by
  have saved := return_restores_capture s cursor memory stack ⟨0, by decide⟩
  change (returned false cursor).reg 1#5 = s.reg 1#5 at saved
  have load := returned_saved false cursor (Crypto.HMACSHA256.RISCV64.frameSlot 0)
    (by decide +kernel)
  have load' : (returned false cursor).reg 1#5 = cursor.mem.read64 (cursor.reg 2#5 + 400#64) := by
    simpa [Crypto.HMACSHA256.RISCV64.frameSlot, frameSlots, Crypto.Poly1305.RISCV64.frameSlotAddress,
      savedOffset] using load
  constructor
  · rw [returned_address, ← load', saved]
  · rw [(returned_effect false cursor).2.1, stack, BitVec.sub_add_cancel]

theorem invalid_compressed_address_stack (s : CPU) :
    (invalidCompressedReturned (entryLoaded s)).pc = s.reg 1#5 &&& ~~~(1#64) ∧
    (invalidCompressedReturned (entryLoaded s)).reg 2#5 = s.reg 2#5 := by
  apply return_capture_address_stack
  · exact (route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory
  · exact (route_header .compressed (entryLoaded s)).stack.trans (entry_facts s).stack

theorem invalid_infinity_header_address_stack (s : CPU) :
    (invalidInfinityHeaderReturned (entryLoaded s)).pc = s.reg 1#5 &&& ~~~(1#64) ∧
    (invalidInfinityHeaderReturned (entryLoaded s)).reg 2#5 = s.reg 2#5 := by
  apply return_capture_address_stack
  · exact (route_header .infinityHeader (afterInfinity (entryLoaded s))).memory.trans
      ((route_header .infinity (afterCompressed (entryLoaded s))).memory.trans
        ((route_header .compressed (entryLoaded s)).memory.trans (entry_facts s).memory))
  · exact (route_header .infinityHeader (afterInfinity (entryLoaded s))).stack.trans
      ((route_header .infinity (afterCompressed (entryLoaded s))).stack.trans
        ((route_header .compressed (entryLoaded s)).stack.trans (entry_facts s).stack))

theorem invalid_tail_address_stack (s : CPU) :
    (invalidTailReturned (entryLoaded s)).pc = s.reg 1#5 &&& ~~~(1#64) ∧
    (invalidTailReturned (entryLoaded s)).reg 2#5 = s.reg 2#5 := by
  apply return_capture_address_stack
  · exact ((returned_effect false (infinityAfterTail (entryLoaded s))).2.2).symm.trans (invalid_tail_memory s)
  · exact (infinity_after_tail_registers (entryLoaded s)).1.trans (entry_facts s).stack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_compressed_fixed (s : CPU) (r : Crypto.RISCV64.Reg)
    (fixed : r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg)) :
    (invalidCompressedReturned (entryLoaded s)).reg r = s.reg r := by
  have keep (ops : List Crypto.AES128CTR.RISCV64.Op) (u : CPU)
      (h : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops u).reg r = u.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register ops u r h
  have safe : ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg),
      ∀ op ∈ finish false ++ HeaderTest.compressed.code ++ [readHeader] ++ capture,
        op.registerTarget ≠ some r := by decide +kernel
  have all := safe r fixed
  exact (keep _ _ (fun op h => all op (by simp [h]))).trans
    ((keep _ _ (fun op h => all op (by simp [h]))).trans
      ((keep _ _ (fun op h => all op (by simp only [List.mem_singleton] at h; simp [h]))).trans
        (keep _ _ (fun op h => all op (by simp [h])))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_infinity_header_fixed (s : CPU) (r : Crypto.RISCV64.Reg)
    (fixed : r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg)) :
    (invalidInfinityHeaderReturned (entryLoaded s)).reg r = s.reg r := by
  have keep (ops : List Crypto.AES128CTR.RISCV64.Op) (u : CPU)
      (h : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops u).reg r = u.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register ops u r h
  have safe : ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg),
      ∀ op ∈ finish false ++ HeaderTest.infinityHeader.code ++ HeaderTest.infinity.code ++ HeaderTest.compressed.code ++ [readHeader] ++ capture, op.registerTarget ≠ some r := by decide +kernel
  have all := safe r fixed
  exact (keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_tail_fixed (s : CPU) (r : Crypto.RISCV64.Reg)
    (fixed : r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg)) :
    (invalidTailReturned (entryLoaded s)).reg r = s.reg r := by
  have keep (ops : List Crypto.AES128CTR.RISCV64.Op) (u : CPU)
      (h : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops u).reg r = u.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register ops u r h
  have safe : ∀ r ∈ ([3#5, 4#5] : List Crypto.RISCV64.Reg),
      ∀ op ∈ finish false ++ [tailBranch] ++ tailScan ++ HeaderTest.infinityHeader.code ++ HeaderTest.infinity.code ++ HeaderTest.compressed.code ++ [readHeader] ++ capture, op.registerTarget ≠ some r := by decide +kernel
  have all := safe r fixed
  exact (keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))).trans ((keep _ _ (fun op h => all op (by simp only [List.mem_append, List.mem_singleton] at h ⊢; tauto))))))))))

#print axioms invalid_infinity_header_paired
#print axioms invalid_infinity_header_entry
#print axioms invalid_infinity_header_reference
#print axioms invalid_compressed_memory
#print axioms invalid_infinity_header_memory
#print axioms invalid_compressed_outside
#print axioms invalid_infinity_header_outside
#print axioms invalid_tail_memory
#print axioms invalid_tail_outside
#print axioms return_restores_capture
#print axioms invalid_compressed_saved
#print axioms invalid_infinity_header_saved
#print axioms invalid_tail_saved
#print axioms return_capture_address_stack
#print axioms invalid_compressed_address_stack
#print axioms invalid_infinity_header_address_stack
#print axioms invalid_tail_address_stack
#print axioms invalid_compressed_fixed
#print axioms invalid_infinity_header_fixed
#print axioms invalid_tail_fixed

end Crypto.BlsG2Uncompress.RISCV64
