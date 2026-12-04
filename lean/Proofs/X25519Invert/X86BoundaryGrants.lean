import Proofs.X25519Invert.X86Initialization
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses data_grants_append loadWord saveWord
  load_word_effect load_word_accesses save_word_accesses storeImmediate store_immediate_effect readWord writeWord)

theorem copy_grants (a : Authority) (s : Cpu) (src dst : GPR) (fromOff toOff : Nat)
    (readLen writeLen : Nat → Nat) (n : Nat)
    (live : s.ms = none) (srcKept : src ≠ .rax) (dstKept : dst ≠ .rax)
    (read : ∀ i < n, DataPermitted a (readWord (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i))))
    (write : ∀ i < n, DataPermitted a (writeWord (s.regs.get dst + BitVec.ofNat 64 (toOff + 8 * i)))) :
    DataGrants a (copyPrefix src dst fromOff toOff readLen writeLen n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let prior := copyPrefix src dst fromOff toOff readLen writeLen n
    let ready := execute prior s
    have frame (k : Nat) : (execute (copyPrefix src dst fromOff toOff readLen writeLen k) s).ms = none ∧
        (∀ r, r ≠ .rax → (execute (copyPrefix src dst fromOff toOff readLen writeLen k) s).regs.get r = s.regs.get r) := by
      induction k with
      | zero => exact ⟨live, fun _ _ => rfl⟩
      | succ k earlier =>
        have effect := transfer_effect _ src dst (fromOff + 8 * k) (toOff + 8 * k) (readLen k) (writeLen k) earlier.1 dstKept
        rw [copyPrefix, Crypto.Poly1305.X86_64.execute_append]
        exact ⟨effect.2.1, fun r neq => (effect.2.2 r neq).trans (earlier.2 r neq)⟩
    have status : ready.ms = none := (frame n).1
    let load := loadWord .rax src (BitVec.ofNat 64 (fromOff + 8 * n)) (readLen n)
    let store := saveWord dst (BitVec.ofNat 64 (toOff + 8 * n)) .rax (writeLen n)
    have loaded : (step load ready).regs.get dst = s.regs.get dst := by
      change (step (loadWord _ _ _ _) ready).regs.get dst = _
      rw [load_word_effect _ _ _ _ _ status, Regs.get_set_ne _ _ _ _ dstKept.symm]
      exact (frame n).2 dst dstKept
    rw [copyPrefix, data_grants_append]
    refine ⟨ih (fun i hi => read i (by omega)) (fun i hi => write i (by omega)), ?_⟩
    change DataGrants a [load, store] ready
    refine ⟨⟨_, load_word_accesses _ _ _ _ _, ?_⟩, ⟨_, save_word_accesses _ _ _ _ _, ?_⟩, trivial⟩
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      rw [show ready.regs.get src = s.regs.get src from (frame n).2 src srcKept]
      exact read n (by omega)
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      rw [loaded]
      exact write n (by omega)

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
