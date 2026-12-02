import Proofs.AES128CTR.X86MixRow

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def transferSourceRegister (addKey : Bool) : GPR := if addKey then .rsi else .rsp
def transferPC (addKey : Bool) : Nat := if addKey then 0x142 else 0x131
def transferEnd (addKey : Bool) : Nat := if addKey then 0x151 else 0x140

def transferCode (addKey : Bool) : List Instr :=
  [mixReadIndexed .rax (transferSourceRegister addKey),
    if addKey then mixXorIndexed .rdi .rax else mixWriteIndexed .rdi .rax]

def transferMemory (s : Cpu) (addKey : Bool) : Mem :=
  let dest := mixIndexedAddress s .rdi
  let source := s.mem.readSize .q (mixIndexedAddress s (transferSourceRegister addKey))
  s.mem.writeSize .q dest (if addKey then s.mem.readSize .q dest ^^^ source else source)

def transferStep (addKey : Bool) (s : Cpu) : Cpu :=
  execute (mixLatch (-15#64) 2) (execute (transferCode addKey) s)

theorem transfer_body_effect (s : Cpu) (addKey : Bool) (live : s.ms = none) :
    let out := execute (transferCode addKey) s
    out.mem = transferMemory s addKey ∧ out.ms = none ∧ out.rip = s.rip + 8#64 ∧
    ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r := by
  let loaded := step (mixReadIndexed .rax (transferSourceRegister addKey)) s
  have load := mix_read_indexed_effect s .rax (transferSourceRegister addKey) live
  have active : loaded.ms = none := by dsimp only [loaded]; rwa [load]
  have contents : loaded.mem = s.mem := by dsimp only [loaded]; rw [load]
  have cursor : loaded.rip = s.rip + 4#64 := by dsimp only [loaded]; rw [load]
  have source : loaded.regs.get .rax = s.mem.readSize .q (mixIndexedAddress s (transferSourceRegister addKey)) := by
    dsimp only [loaded]
    rw [load]
    change (s.regs.set .rax _).get .rax = _
    exact Regs.get_set_same _ _ _
  have preserved (r : GPR) (other : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    dsimp only [loaded]
    rw [load]
    change (s.regs.set .rax _).get r = _
    exact Regs.get_set_ne _ _ _ _ other.symm
  have address : mixIndexedAddress loaded .rdi = mixIndexedAddress s .rdi := by
    simp only [mixIndexedAddress, preserved .rdi (by decide), preserved .rcx (by decide)]
  cases addKey with
  | false =>
    have shape : execute (transferCode false) s = step (mixWriteIndexed .rdi .rax) loaded := rfl
    rw [shape, mix_write_indexed_effect _ _ _ active]
    refine ⟨?_, active, ?_, preserved⟩
    · change loaded.mem.writeSize .q (mixIndexedAddress loaded .rdi) (loaded.regs.get .rax) = _
      rw [contents, address, source]
      rfl
    · change loaded.rip + 4#64 = _
      rw [cursor, BitVec.add_assoc]
      rfl
  | true =>
    have shape : execute (transferCode true) s = step (mixXorIndexed .rdi .rax) loaded := rfl
    rw [shape]
    obtain ⟨mem, regs, wake, pc⟩ := mix_xor_indexed_effect loaded .rdi .rax active
    refine ⟨?_, wake, ?_, fun r other => (congrArg (·.get r) regs).trans (preserved r other)⟩
    · change (step (mixXorIndexed .rdi .rax) loaded).mem = _
      rw [mem, contents, address, source]
      rfl
    · change (step (mixXorIndexed .rdi .rax) loaded).rip = _
      rw [pc, cursor, BitVec.add_assoc]
      rfl

theorem transfer_step_effect (s : Cpu) (base : Val) (addKey : Bool) (i : Fin 8)
    (live : s.ms = none) (pc : s.rip = mixPC base (transferPC addKey))
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (loop : canonical (mixPC base (transferPC addKey)) = true) :
    let out := transferStep addKey s
    out.mem = transferMemory s addKey ∧ out.ms = none ∧ out.regs.get .rcx = BitVec.ofNat 64 (i.val + 1) ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r) ∧
    out.rip = mixPC base (if i.val + 1 < 8 then transferPC addKey else transferEnd addKey) := by
  let body := execute (transferCode addKey) s
  obtain ⟨memory, active, cursor, regs⟩ := transfer_body_effect s addKey live
  have atLatch : canonical (body.rip + (5#64 + BitVec.ofNat 64 2 + (-15#64))) = true := by
    rw [cursor, pc, BitVec.add_assoc, show 8#64 + (5#64 + BitVec.ofNat 64 2 + (-15#64)) = 0#64 from rfl,
      BitVec.add_zero]
    exact loop
  obtain ⟨count, mem, run, jump⟩ := mix_latch_effect body i (-15#64) 2 active ((regs .rcx (by decide)).trans index) atLatch
  unfold transferStep
  refine ⟨mem.trans memory, run, ?_, ?_, ?_⟩
  · change (execute (mixLatch (-15#64) 2) body).regs.get .rcx = _
    rw [count]
    exact Regs.get_set_same _ _ _
  · intro r scratch counter
    change (execute (mixLatch (-15#64) 2) body).regs.get r = _
    rw [count, Regs.get_set_ne _ _ _ _ counter.symm]
    exact regs r scratch
  · change (execute (mixLatch (-15#64) 2) body).rip = _
    rw [jump, cursor, pc]
    by_cases more : i.val + 1 < 8
    · rw [if_pos more, if_pos more, BitVec.add_assoc,
        show 8#64 + (5#64 + BitVec.ofNat 64 2 + (-15#64)) = 0#64 from rfl, BitVec.add_zero]
    · rw [if_neg more, if_neg more, BitVec.add_assoc,
        show 8#64 + (5#64 + BitVec.ofNat 64 2 + 0#64) = BitVec.ofNat 64 15 from rfl, mix_pc_add]
      cases addKey <;> rfl

end Crypto.AES128CTR.X86_64
