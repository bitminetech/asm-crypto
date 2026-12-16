import Proofs.KzgComputeChallenge.RISCVValidateNext
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_advance reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode run_append scalar move near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp)

@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def hashReady (s : CPU) : CPU :=
  let a := (s.put 5#5 131072#64).put 5#5 131216#64
  let b := ((a.put 13#5 (s.reg 21#5 + 131216#64)).put 10#5 (s.reg 9#5)).put 11#5 (s.reg 18#5)
  let c := ((b.put 5#5 131072#64).put 5#5 131248#64).put 12#5 (s.reg 21#5 + 131248#64)
  let d := (c.put 5#5 131072#64).put 5#5 131240#64
  (d.advance 40).write (s.mem.write64 (s.reg 21#5 + 131248#64) 131240#64)

theorem prepare_hash_effect (s : CPU) :
    runCode prepareHash s = hashReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareHash, hashReady, high, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.write, Crypto.RISCV64.Width.store, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure HashArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = hashBase base
  stack : u.reg 2#5 = localStack s
  input : u.reg 10#5 = (buffers s n).input.base
  key : u.reg 11#5 = (buffers s n).commit.base
  work : u.reg 12#5 = (buffers s n).transcript.base
  digest : u.reg 13#5 = (buffers s n).digest.base

private theorem hash_reg_write (s : CPU) (m : Arm64.Memory) (r : Reg) : (s.write m).reg r = s.reg r := rfl

private theorem regs_hash {base : Addr} {s u : CPU} {n : Nat}
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 9#5 = (buffers s n).input.base)
    (comm : u.reg 18#5 = (buffers s n).commit.base)
    (r1 : u.reg 21#5 = (buffers s n).poly.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := hashReady u
      v.reg 2#5 = localStack s ∧
      v.reg 10#5 = (buffers s n).input.base ∧
      v.reg 11#5 = (buffers s n).commit.base ∧
      v.reg 12#5 = (buffers s n).transcript.base ∧
      v.reg 13#5 = (buffers s n).digest.base ∧
      v.reg 9#5 = (buffers s n).input.base ∧
      v.reg 18#5 = (buffers s n).commit.base ∧
      v.reg 20#5 = (buffers s n).output.base ∧
      v.reg 21#5 = (buffers s n).poly.base := by
  simp (config := {decide := true}) [hashReady,hash_reg_write,reg_advance,reg_put,stack,r0,comm,r1,r2,countAddress]
  all_goals try simp only [buffers,Buffers.input,Buffers.commit,Buffers.digest,Buffers.transcript,Buffers.point,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  exact ⟨rfl,rfl⟩

private theorem preserve_hash (v : CPU) (i : Crypto.RISCV64.Reg) (d : i ≠ 1#5) :
    (hashCall.step v).reg i = v.reg i := by
  unfold hashCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_hash {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 86#64)
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 9#5 = (buffers s n).input.base)
    (comm : u.reg 18#5 = (buffers s n).commit.base)
    (r1 : u.reg 21#5 = (buffers s n).poly.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := runCode (prepareHash ++ [hashCall]) u
      HashArgs base s v n ∧
      v.mem = u.mem.write64 (buffers s n).transcript.base 131240#64 ∧ v.reg 1#5 = base + 130#64 ∧
      v.reg 9#5 = (buffers s n).input.base ∧
      v.reg 18#5 = (buffers s n).commit.base ∧
      v.reg 20#5 = (buffers s n).output.base ∧
      v.reg 21#5 = (buffers s n).poly.base := by
  dsimp only
  rw [run_append,prepare_hash_effect u]
  have site : (hashReady u).pc = base + BitVec.ofNat 64 riscvHashCall := by
    change u.pc + 40#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := hash_edge (base := base) (s := hashReady u) site
  obtain ⟨q2,q10,q11,q12,q13,q9,q18,q20,q21⟩ := regs_hash (base := base) (s := s) (n := n) stack r0 comm r1 r2
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  exact ⟨⟨edge.1,
    (preserve_hash (hashReady u) 2#5 (by decide)).trans q2,
    (preserve_hash (hashReady u) 10#5 (by decide)).trans q10,
    (preserve_hash (hashReady u) 11#5 (by decide)).trans q11,
    (preserve_hash (hashReady u) 12#5 (by decide)).trans q12,
    (preserve_hash (hashReady u) 13#5 (by decide)).trans q13⟩,edge.2.2.trans (by change u.mem.write64 (u.reg 21#5 + 131248#64) 131240#64 = _; rw [r1]; simp [Buffers.transcript,Buffers.poly,regionSlice,BitVec.add_assoc]),edge.2.1,
    (preserve_hash (hashReady u) 9#5 (by decide)).trans q9,
    (preserve_hash (hashReady u) 18#5 (by decide)).trans q18,
    (preserve_hash (hashReady u) 20#5 (by decide)).trans q20,
    (preserve_hash (hashReady u) 21#5 (by decide)).trans q21⟩

end Crypto.Kzg.ComputeChallenge.RISCV64
