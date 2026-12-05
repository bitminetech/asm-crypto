import Proofs.KzgFrInverse.RISCVFrame
import Proofs.KzgFrInverse.RISCVScan

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def restoreLoads (locals : Nat) (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (locals + 8 * i))) 2)

private def loadWord (locals : Nat) (s : CPU) (stack : Addr) (memory : Arm64.Memory) (slot : Reg × Nat) : CPU :=
  s.put slot.1 (memory.read64 (stack + BitVec.ofNat 64 (locals + 8 * slot.2)))

def restoredWords (locals : Nat) (s : CPU) : CPU := saved.zipIdx.foldl (fun state => loadWord locals state (s.reg 2#5) s.mem) s

private theorem reload_advance (locals : Nat) (slots : List (Reg × Nat)) (s : CPU)
    (stack : Addr) (memory : Arm64.Memory) (width : Nat) :
    slots.foldl (fun state => loadWord locals state stack memory) (s.advance width) =
      (slots.foldl (fun state => loadWord locals state stack memory) s).advance width := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    change rest.foldl (fun state => loadWord locals state stack memory) ((loadWord locals s stack memory slot).advance width) = _
    exact ih _

private theorem read_slots (locals : Nat) (s : CPU) (slots : List (Reg × Nat)) (notStack : ∀ item ∈ slots, item.1 ≠ 2#5) :
    run (restoreLoads locals slots) s =
      {(slots.foldl (fun state => loadWord locals state (s.reg 2#5) s.mem) s) with
        pc := s.pc + BitVec.ofNat 64 (2 * slots.length)} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot rest ih =>
    let next := loadWord locals s (s.reg 2#5) s.mem slot
    let advanced := next.advance 2
    have sameStack : advanced.reg 2#5 = s.reg 2#5 := by
      simp only [advanced, next, loadWord, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
      exact if_neg (Ne.symm (notStack slot List.mem_cons_self))
    change run (restoreLoads locals rest) advanced = _
    rw [ih _ (fun item inTail => notStack item (List.mem_cons_of_mem _ inTail)), sameStack]
    have sameMemory : advanced.mem = s.mem := rfl
    rw [sameMemory]
    change {(rest.foldl (fun state => loadWord locals state (s.reg 2#5) s.mem) (next.advance 2)) with
      pc := advanced.pc + BitVec.ofNat 64 (2 * rest.length)} = _
    rw [reload_advance locals]
    change {(rest.foldl (fun state => loadWord locals state (s.reg 2#5) s.mem) next) with
      pc := s.pc + 2#64 + BitVec.ofNat 64 (2 * rest.length)} = _
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * rest.length))]


def epilogue (locals : Nat) : List Op :=
  restoreLoads locals saved.zipIdx ++
    [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation locals))) 2, scalar .ret 2]

def afterFrame (locals : Nat) (s : CPU) : CPU :=
  {(restoredWords locals s).put 2#5 (s.reg 2#5 + BitVec.ofNat 64 (allocation locals)) with
    pc := s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 locals) &&& (-2#64)}

set_option maxRecDepth 8192 in
theorem frame_exit (locals : Nat) (s : CPU) : run (epilogue locals) s = afterFrame locals s := by
  unfold epilogue
  rw [run_append, read_slots locals s _ (by decide +kernel)]
  simp (config := {decide := true}) [run, scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    restoredWords, afterFrame, saved, loadWord, CPU.reg, CPU.put, CPU.advance, Vector.set_set]

set_option maxRecDepth 8192 in
theorem epilogue_decode :
    (List.range 15).map (fun i => inverseAt (0x28 + 2 * i)) = (epilogue 0).map some ∧
      (List.range 15).map (fun i => powerAt (0xca + 2 * i)) = (epilogue 64).map some := by
  decide +kernel

end Crypto.Kzg.FrInverse.RISCV64
