import Proofs.KzgFk20.RISCVPublic
import Proofs.KzgFk20.Padding
import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgFk20.RISCVOperations

namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4800000

def CopyKept (s t : CPU) : Prop :=
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

open Crypto.RISCV64 (Access)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
variable {s t : CPU}

def FixedTrace (a : List Op) := ∀ {s t : CPU}, s.pc = t.pc →
    observations a s = observations a t ∧ (observations a s).length = a.length

theorem fixed_cons {op : Op} {a : List Op}
    (fetch : ∀ s, op.accesses s = [Access.fetch s.pc op.width])
    (next : ∀ s, (op.step s).pc = s.pc + BitVec.ofNat 64 op.width) (h : FixedTrace a) :
    FixedTrace (op :: a) := by
  intro s t pc
  have hp : (op.step s).pc = (op.step t).pc := by rw [next,next,pc]
  obtain ⟨e,n⟩ := h hp
  simp only [observations,fetch,pc,e,List.length_cons]
  rw [e] at n
  simp [n]

theorem copy_axes : copyY = copyX := by decide +kernel
theorem padX_public (pc : s.pc = t.pc) :
    observations padX s = observations padX t ∧ (observations padX s).length = 8 := by
  rw [padX_bytes]
  have h : FixedTrace padXOps := by
    unfold padXOps
    repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
    exact fun _ => ⟨rfl,rfl⟩
  exact h pc

theorem padX_grants : DataGrants padX s := by
  rw [padX_bytes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem padX_effect (s : CPU) :
    let t := execute padX s
    CopyKept s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 26#64 ∧
    t.reg 14#5 = (s.reg 23#5 * 144#64 + s.reg 22#5) ∧ t.reg 30#5 = (s.reg 23#5 * 144#64 + s.reg 22#5) ∧ t.reg 29#5 = s.pc + 4178#64 ∧ t.reg 7#5 = 6#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,CopyKept,padX_bytes,padXOps,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.add_comm,BitVec.sub_eq_add_neg]
  all_goals rfl

theorem padY_public (pc : s.pc = t.pc) :
    observations padY s = observations padY t ∧ (observations padY s).length = 5 := by
  rw [padY_bytes]
  have h : FixedTrace padYOps := by
    unfold padYOps
    repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
    exact fun _ => ⟨rfl,rfl⟩
  exact h pc

theorem padY_grants : DataGrants padY s := by
  rw [padY_bytes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem padY_effect (s : CPU) :
    let t := execute padY s
    CopyKept s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 18#64 ∧
    t.reg 14#5 = s.reg 14#5 ∧ t.reg 30#5 = s.reg 14#5 + 48#64 ∧ t.reg 29#5 = s.pc + 4134#64 ∧ t.reg 7#5 = 6#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,CopyKept,padY_bytes,padYOps,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.add_comm,BitVec.sub_eq_add_neg]
  all_goals rfl

theorem padZ_public (pc : s.pc = t.pc) :
    observations padZ s = observations padZ t ∧ (observations padZ s).length = 2 := by
  rw [padZ_bytes]
  have h : FixedTrace padZOps := by
    unfold padZOps
    repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
    exact fun _ => ⟨rfl,rfl⟩
  exact h pc

theorem padZ_grants : DataGrants padZ s := by
  rw [padZ_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem padZ_effect (s : CPU) :
    let t := execute padZ s
    CopyKept s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 ∧
    t.reg 14#5 = s.reg 14#5 ∧ t.reg 30#5 = s.reg 14#5 + 96#64 ∧ t.reg 29#5 = s.reg 29#5 ∧ t.reg 7#5 = 6#64 := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,CopyKept,padZ_bytes,padZOps,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals try simp [BitVec.add_comm,BitVec.sub_eq_add_neg]
  all_goals rfl

end Crypto.Kzg.Fk20.RISCV64
