import Proofs.Secp256k1PublicKey.X86PublicChild

namespace Crypto.Secp256k1.PublicKey.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.PointAdd.X86_64 (CopyLayout copyAt copies source destination)
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem copy_word_public (shape : CopyLayout) (i : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get shape.fromReg = t.regs.get shape.fromReg)
    (dst : s.regs.get shape.toReg = t.regs.get shape.toReg)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (copyAt shape i) s = parentTrace (copyAt shape i) t := by
  simp [copyAt, Crypto.P256.PointAdd.X86_64.copyWord, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  rw [step_mov_reg_mem _ _ _ liveS rfl, step_mov_reg_mem _ _ _ liveT rfl]
  simp [Cpu.setRip, Cpu.setReg, Regs.get_set_ne, Ne.symm shape.notTarget, pc, src, dst]

theorem copies_public (shape : CopyLayout) (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get shape.fromReg = t.regs.get shape.fromReg)
    (dst : s.regs.get shape.toReg = t.regs.get shape.toReg)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (copies shape n) s = parentTrace (copies shape n) t := by
  have parts (n : Nat) : copies shape (n + 1) = copies shape n ++ copyAt shape n := by
    rw [copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have frame (n : Nat) (cpu : Cpu) (live : cpu.ms = none) :
      (execute (copies shape n) cpu).ms = none ∧
      (execute (copies shape n) cpu).rip = cpu.rip + BitVec.ofNat 64 (((copies shape n).map Instr.len).sum) ∧
      ∀ r, r ≠ .rax → (execute (copies shape n) cpu).regs.get r = cpu.regs.get r := by
    induction n with
    | zero => simp [copies, execute, live]
    | succ n ih =>
      rw [parts, Crypto.Poly1305.X86_64.execute_append,
        Crypto.P256.PointAdd.X86_64.one_word _ _ _ ih.1]
      refine ⟨ih.1, ?_, ?_⟩
      · simp only [List.map_append, List.sum_append, BitVec.ofNat_add, ← BitVec.add_assoc]
        rw [ih.2.1]
        simp [copyAt, Crypto.P256.PointAdd.X86_64.copyWord, BitVec.ofNat_add, BitVec.add_assoc]
      · intro r away
        exact (Regs.get_set_ne _ _ _ _ (Ne.symm away)).trans (ih.2.2 r away)
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := frame n s liveS
    have b := frame n t liveT
    have p : (execute (copies shape n) s).rip = (execute (copies shape n) t).rip := by rw [a.2.1, b.2.1, pc]
    have x : (execute (copies shape n) s).regs.get shape.fromReg = (execute (copies shape n) t).regs.get shape.fromReg := by
      rw [a.2.2 _ shape.notSource, b.2.2 _ shape.notSource, src]
    have y : (execute (copies shape n) s).regs.get shape.toReg = (execute (copies shape n) t).regs.get shape.toReg := by
      rw [a.2.2 _ shape.notTarget, b.2.2 _ shape.notTarget, dst]
    rw [parts, trace_append, trace_append, ih, copy_word_public shape n p x y a.1 b.1]

end Crypto.Secp256k1.PublicKey.X86_64
