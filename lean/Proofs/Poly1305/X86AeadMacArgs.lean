import Proofs.Poly1305.X86AeadAbsorb
import Proofs.Poly1305.X86AeadInput

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte dataAccesses operandAccess savedReg)
open Crypto.ChaCha20.X86_64 (execute fromReg)

theorem word_read_permitted {a : Authority} {p : Word}
    (grants : ∀ i < 8, Readable a (p + BitVec.ofNat 64 i)) : DataPermitted a (readWord p) := by
  rintro address ⟨i, hi, rfl⟩
  exact grants i hi

theorem word_write_permitted {a : Authority} {p : Word}
    (grants : ∀ i < 8, Writable a (p + BitVec.ofNat 64 i)) : DataPermitted a (writeWord p) := by
  rintro address ⟨i, hi, rfl⟩
  exact grants i hi

theorem load_word_accesses (s : Cpu) (dst base : GPR) (offset : Word) (width : Nat) :
    localAccesses s (loadWord dst base offset width) = some [readWord (s.regs.get base + offset)] := by
  simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, readWord]

theorem save_word_accesses (s : Cpu) (base : GPR) (offset : Word) (src : GPR) (width : Nat) :
    localAccesses s (saveWord base offset src width) = some [writeWord (s.regs.get base + offset)] := by
  simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, writeWord]

theorem lea_word_accesses (s : Cpu) (dst base : GPR) (offset : Word) (width : Nat) :
    localAccesses s (leaWord dst base offset width) = some [] := rfl

theorem move_accesses (s : Cpu) (dst src : GPR) : localAccesses s (move dst src) = some [] := rfl
theorem immediate_accesses (s : Cpu) (dst : GPR) (value : Word) : localAccesses s (immediate dst value) = some [] := rfl
theorem add_reg_accesses (s : Cpu) (dst src : GPR) : localAccesses s (addReg dst src) = some [] := rfl

private theorem immediate_store_accesses (s : Cpu) (offset value : Word) (width : Nat) :
    localAccesses s (storeImmediate .rsp offset value width) = some [writeWord (s.regs.get .rsp + offset)] := by
  simp [storeImmediate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, Size.bytes, writeWord, BitVec.add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem aad_args_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents aeadAadArgs s = some [readWord (s.regs.get .r13 + 8#64), readWord (s.regs.get .r13 + 16#64),
      writeWord (s.regs.get .rsp), writeWord (s.regs.get .rsp + 8#64)] := by
  simp only [aeadAadArgs, aeadControlArgs, dataEvents, save_word_accesses, immediate_store_accesses, lea_word_accesses, load_word_accesses, add_reg_accesses, immediate_accesses,
    Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, add_reg_effect, save_word_effect, store_immediate_effect, live, Regs.get_set_ne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem data_args_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents aeadDataArgs s = some [readWord (s.regs.get .rsp + 160#64),
      writeWord (s.regs.get .rsp), writeWord (s.regs.get .rsp + 8#64)] := by
  simp only [aeadDataArgs, aeadControlArgs, dataEvents, save_word_accesses, immediate_store_accesses, lea_word_accesses, load_word_accesses, move_accesses, immediate_accesses,
    Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp (config := {decide := true}) [lea_word_effect, load_word_effect, move_effect, save_word_effect, store_immediate_effect, live, Regs.get_set_ne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4300000 in
theorem lengths_args_accesses (s : Cpu) (live : s.ms = none) :
    dataEvents aeadLengthsArgs s = some [readWord (s.regs.get .r13 + 16#64),
      writeWord (s.regs.get .rsp + 128#64), writeWord (s.regs.get .rsp + 136#64),
      writeWord (s.regs.get .rsp), writeWord (s.regs.get .rsp + 8#64)] := by
  simp only [aeadLengthsArgs, dataEvents, immediate_store_accesses, lea_word_accesses, load_word_accesses, save_word_accesses,
    move_accesses, immediate_accesses, Option.bind_some, Option.map_some, List.nil_append, List.append_nil, List.cons_append]
  simp (config := {decide := true}) [load_word_effect, save_word_effect, move_effect, lea_word_effect, store_immediate_effect, live, Regs.get_set_ne]

theorem emit_args_accesses (s : Cpu) : dataEvents aeadEmitArgs s = some [] := by rfl

private theorem aead_control_write {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (i : Nat) (fit : i < 16) :
    DataPermitted call.authority (writeWord (s.regs.get .rsp + BitVec.ofNat 64 i)) := by
  apply word_write_permitted
  intro j hi
  rw [stack, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.stack_write (136 + (i + j)) (by omega)

theorem aead_aad_args_grants {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (live : s.ms = none) (arg : s.regs.get .r13 = (aeadAad call.cpu call.aad).base)
    (stack : s.regs.get .rsp = aeadWorkspace call.cpu) : DataGrants call.authority aeadAadArgs s := by
  apply data_grants_of_events (aad_args_accesses s live)
  intro access member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [arg]
    exact word_read_permitted (call.header_read _ (by simp [aeadReads, aeadAad]) call.aad_header 8 (by change 8 + 8 ≤ 24; decide))
  · rw [arg]
    exact word_read_permitted (call.header_read _ (by simp [aeadReads, aeadAad]) call.aad_header 16 (by change 16 + 8 ≤ 24; decide))
  · simpa using aead_control_write call s stack 0 (by decide)
  · exact aead_control_write call s stack 8 (by decide)

theorem aead_data_args_grants {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu) :
    DataGrants call.authority aeadDataArgs s := by
  apply data_grants_of_events (data_args_accesses s live)
  intro access member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · apply word_read_permitted
    intro i hi
    rw [stack, aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 160#64]
    change Readable call.authority ((aeadStack call.cpu).base + 296#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_read (296 + i) (by omega)
  · simpa using aead_control_write call s stack 0 (by decide)
  · exact aead_control_write call s stack 8 (by decide)

theorem aead_lengths_args_grants {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (live : s.ms = none) (arg : s.regs.get .r13 = (aeadAad call.cpu call.aad).base)
    (stack : s.regs.get .rsp = aeadWorkspace call.cpu) :
    DataGrants call.authority aeadLengthsArgs s := by
  apply data_grants_of_events (lengths_args_accesses s live)
  intro access member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rw [arg]
    apply word_read_permitted
    exact call.header_read _ (by simp [aeadReads, aeadAad]) call.aad_header 16 (by change 16 + 8 ≤ 24; decide)
  · apply word_write_permitted
    intro i hi
    rw [stack, aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 128#64]
    change Writable call.authority ((aeadStack call.cpu).base + 264#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_write (264 + i) (by omega)
  · apply word_write_permitted
    intro i hi
    rw [stack, aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 136#64]
    change Writable call.authority ((aeadStack call.cpu).base + 272#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_write (272 + i) (by omega)
  · simpa using aead_control_write call s stack 0 (by decide)
  · exact aead_control_write call s stack 8 (by decide)

end Crypto.Poly1305.X86_64
