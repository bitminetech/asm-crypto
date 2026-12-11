import Proofs.X25519Invert.X86Initialization
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses data_grants_append loadWord saveWord
  load_word_effect load_word_accesses save_word_accesses storeImmediate store_immediate_effect readWord writeWord)

private theorem immediate_store_accesses (s : Cpu) (base : GPR) (offset imm : Val) (len : Nat) :
    localAccesses s (storeImmediate base offset imm len) = some [writeWord (s.regs.get base + offset)] := by
  simp [storeImmediate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    fromReg, Ea.addr, Ea.offset, writeWord]

set_option maxRecDepth 8192 in
theorem accumulator_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (write : ∀ i : Fin 4, DataPermitted a (writeWord (s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (8 * i.val)))) :
    DataGrants a setAccumulator s := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  rw [BitVec.add_assoc] at w0 w1 w2 w3
  change DataPermitted a (writeWord (s.regs.get .rsp + 32#64)) at w0
  change DataPermitted a (writeWord (s.regs.get .rsp + 40#64)) at w1
  change DataPermitted a (writeWord (s.regs.get .rsp + 48#64)) at w2
  change DataPermitted a (writeWord (s.regs.get .rsp + 56#64)) at w3
  simp only [setAccumulator, DataGrants, immediate_store_accesses, store_immediate_effect, live,
    Option.some.injEq, exists_eq_left, List.mem_singleton, forall_eq]
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact w0
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact w1
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact w2
  · intro a ha; obtain rfl := List.mem_singleton.mp ha; exact w3

end Crypto.X25519.Invert.X86_64
