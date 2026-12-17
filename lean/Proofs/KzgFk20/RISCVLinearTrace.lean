import Proofs.KzgFk20.RISCVPrepare
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

set_option maxHeartbeats 12000000
set_option maxRecDepth 32000


open Crypto.X25519.Invert.RISCV64 (observations_append dataGrants_append)
def reserve := linearArgsOps.take 13
def stores := (linearArgsOps.drop 13).take 6
def moves := linearArgsOps.drop 19
theorem linear_split : linearArgs = reserve ++ stores ++ moves := by decide +kernel

theorem reserve_trace : FixedTrace reserve := by
  simp only [reserve,linearArgsOps,List.take_succ_cons,List.take_zero]
  repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
  exact fun _ => ⟨rfl,rfl⟩

theorem moves_trace : FixedTrace moves := by
  simp only [moves,linearArgsOps,List.drop_succ_cons,List.drop_zero]
  repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
  exact fun _ => ⟨rfl,rfl⟩

theorem reserve_effect (s : CPU) :
    let t := execute reserve s
    t.pc = s.pc + 46#64 ∧ t.reg 14#5 = s.reg 19#5 + 548864#64 ∧ t.mem = s.mem := by
  have regW (s : CPU) (a : Arm64.Memory) (j : BitVec 5) : (s.write a).reg j = s.reg j := rfl
  have memW (s : CPU) (a : Arm64.Memory) : (s.write a).mem = a := rfl
  have pcW (s : CPU) (a : Arm64.Memory) : (s.write a).pc = s.pc := rfl
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,reserve,linearArgsOps,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,pcW,memW,regW,Crypto.RISCV64.Width.store,
    execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]

  all_goals simp [BitVec.add_assoc]

theorem stores_trace (pc : s.pc = t.pc) (ptr : s.reg 14#5 = t.reg 14#5) :
    observations stores s = observations stores t ∧ (observations stores s).length = 6 ∧
    (execute stores s).pc = (execute stores t).pc := by
  simp (config := {decide := true}) [CPU.write,execute,stores,linearArgsOps,pc,ptr,BitVec.add_assoc,Crypto.RISCV64.memory_put,Crypto.RISCV64.memory_advance,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]




  all_goals exact ptr

theorem stores_permission
    (a : s.mem.canWrite (s.reg 14#5) 8 = true)
    (b : s.mem.canWrite (s.reg 14#5 + 8#64) 8 = true)
    (p : (s.reg 14#5).toNat % 8 = 0)
    (q : (s.reg 14#5 + 8#64).toNat % 8 = 0) : DataGrants stores s := by
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,trivial⟩
  all_goals simp (config := {decide := true}) [CPU.write,Access.permitted,Crypto.RISCV64.Width.bytes,a,b,p,q,
    Crypto.RISCV64.memory_put,Crypto.RISCV64.memory_advance,BitVec.add_assoc,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]




  all_goals exact ⟨p,b⟩

theorem linearArgs_public (pc : s.pc = t.pc) (work : s.reg 19#5 = t.reg 19#5) :
    observations linearArgs s = observations linearArgs t ∧ (observations linearArgs s).length = 25 := by
  have a := reserve_trace pc
  obtain ⟨px,x,_⟩ := reserve_effect s
  obtain ⟨py,y,_⟩ := reserve_effect t
  have z := stores_trace (s := execute reserve s) (t := execute reserve t) (by rw [px,py,pc]) (by rw [x,y,work])
  have m := moves_trace z.2.2
  simp only [linear_split,observations_append,execute_join,List.length_append]
  exact ⟨by rw [a.1,z.1,m.1],by rw [a.2,z.2.1,m.2];rfl⟩

theorem linearArgs_grants
    (a : s.mem.canWrite (s.reg 19#5 + 548864#64) 8 = true)
    (b : s.mem.canWrite (s.reg 19#5 + 548872#64) 8 = true)
    (p : (s.reg 19#5 + 548864#64).toNat % 8 = 0)
    (q : (s.reg 19#5 + 548872#64).toNat % 8 = 0) : DataGrants linearArgs s := by
  simp only [linear_split,dataGrants_append,execute_join]
  obtain ⟨_,x,m⟩ := reserve_effect s
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  apply stores_permission
  · rw [m,x];exact a
  · rw [m,x,BitVec.add_assoc];exact b
  · rw [x];exact p
  · rw [x,BitVec.add_assoc];exact q

end Crypto.Kzg.Fk20.RISCV64
