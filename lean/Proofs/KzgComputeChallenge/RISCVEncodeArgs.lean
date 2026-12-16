import Proofs.KzgComputeChallenge.RISCVHashReturn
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

def encodeReady (s : CPU) : CPU :=
  (((s.put 31#5 131216).put 10#5 (s.reg 21#5 + 131216#64)).put 11#5 (s.reg 20#5)).advance 14

theorem prepare_encode_effect (s : CPU) :
    runCode prepareEncode s = encodeReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareEncode, encodeReady, high, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure EncodeArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = encodeBase base
  stack : u.reg 2#5 = localStack s
  input : u.reg 10#5 = (buffers s n).digest.base
  dest : u.reg 11#5 = (buffers s n).output.base

private theorem regs_encode {base : Addr} {s u : CPU} {n : Nat}
    (stack : u.reg 2#5 = localStack s)
    (r1 : u.reg 21#5 = (buffers s n).poly.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := encodeReady u
      v.reg 2#5 = localStack s ∧
      v.reg 10#5 = (buffers s n).digest.base ∧
      v.reg 11#5 = (buffers s n).output.base := by
  simp (config := {decide := true}) [encodeReady,reg_advance,reg_put,stack,r1,r2,countAddress]
  all_goals try simp only [buffers,Buffers.input,Buffers.digest,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  all_goals rfl

private theorem preserve_encode (v : CPU) (i : Crypto.RISCV64.Reg) (d : i ≠ 1#5) :
    (encodeCall.step v).reg i = v.reg i := by
  unfold encodeCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_encode {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 130#64)
    (stack : u.reg 2#5 = localStack s)
    (r1 : u.reg 21#5 = (buffers s n).poly.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := runCode (prepareEncode ++ [encodeCall]) u
      EncodeArgs base s v n ∧
      v.mem = u.mem ∧ v.reg 1#5 = base + 148#64 := by
  dsimp only
  rw [run_append,prepare_encode_effect u]
  have site : (encodeReady u).pc = base + BitVec.ofNat 64 riscvEncodeCall := by
    change u.pc + 14#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := encode_edge (base := base) (s := encodeReady u) site
  obtain ⟨q2,q10,q11⟩ := regs_encode (base := base) (s := s) (n := n) stack r1 r2
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  exact ⟨⟨edge.1,
    (preserve_encode (encodeReady u) 2#5 (by decide)).trans q2,
    (preserve_encode (encodeReady u) 10#5 (by decide)).trans q10,
    (preserve_encode (encodeReady u) 11#5 (by decide)).trans q11⟩,edge.2.2,edge.2.1⟩

end Crypto.Kzg.ComputeChallenge.RISCV64
