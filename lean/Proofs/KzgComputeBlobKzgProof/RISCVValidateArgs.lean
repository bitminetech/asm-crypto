import Proofs.KzgComputeBlobKzgProof.RISCVPair
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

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

def validateReady (s : CPU) : CPU :=
  (((((s.put 22#5 (s.reg 20#5 + 8#64)).put 5#5 131072).put 23#5 (s.reg 20#5 + 131080#64)).put
    10#5 (s.reg 19#5)).put 11#5 (s.reg 20#5 + 131144#64)).advance 18

theorem prepare_validate_effect (s : CPU) :
    runCode prepareValidate s = validateReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareValidate, validateReady, high, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure ValidateArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = validateBase base
  stack : u.reg 2#5 = localStack s
  input : u.reg 10#5 = (buffers s n).encoded.base
  point : u.reg 11#5 = (buffers s n).point.base

private theorem regs_validate {base : Addr} {s u : CPU} {n : Nat}
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 18#5 = (buffers s n).input.base)
    (comm : u.reg 19#5 = (buffers s n).encoded.base)
    (r1 : u.reg 20#5 = (buffers s n).scratch.base)
    (r2 : u.reg 21#5 = (buffers s n).output.base)
    : let v := validateReady u
      v.reg 2#5 = localStack s ∧
      v.reg 10#5 = (buffers s n).encoded.base ∧
      v.reg 11#5 = (buffers s n).point.base ∧
      v.reg 18#5 = (buffers s n).input.base ∧
      v.reg 19#5 = (buffers s n).encoded.base ∧
      v.reg 21#5 = (buffers s n).output.base ∧
      v.reg 22#5 = (buffers s n).poly.base ∧
    v.reg 23#5 = (buffers s n).scalar.base ∧
    v.reg 9#5 = u.reg 9#5 := by
  simp (config := {decide := true}) [validateReady,reg_advance,reg_put,stack,r0,comm,r1,r2,countAddress]
  all_goals try simp only [buffers,Buffers.input,Buffers.point,Buffers.scalar,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  all_goals rfl

private theorem preserve_validate (v : CPU) (i : Crypto.RISCV64.Reg) (d : i ≠ 1#5) :
    (validateCall.step v).reg i = v.reg i := by
  unfold validateCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem validate_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvValidateCall) :
    (validateCall.step s).pc = validateBase base ∧ (validateCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvValidateCall + 4) ∧
      (validateCall.step s).mem = s.mem := by
  unfold validateCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvValidateCall + BitVec.ofInt 64 (riscvValidateDelta - riscvValidateCall) =
      BitVec.ofInt 64 riscvValidateDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, validateBase, inputAddress]

theorem send_validate {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 50#64)
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 18#5 = (buffers s n).input.base)
    (comm : u.reg 19#5 = (buffers s n).encoded.base)
    (r1 : u.reg 20#5 = (buffers s n).scratch.base)
    (r2 : u.reg 21#5 = (buffers s n).output.base)
    : let v := runCode (prepareValidate ++ [validateCall]) u
      ValidateArgs base s v n ∧
      v.mem = u.mem ∧ v.reg 1#5 = base + 72#64 ∧
      v.reg 18#5 = (buffers s n).input.base ∧
      v.reg 19#5 = (buffers s n).encoded.base ∧
      v.reg 21#5 = (buffers s n).output.base ∧
      v.reg 22#5 = (buffers s n).poly.base ∧
    v.reg 23#5 = (buffers s n).scalar.base ∧
    v.reg 9#5 = u.reg 9#5 := by
  dsimp only
  rw [run_append,prepare_validate_effect u]
  have site : (validateReady u).pc = base + BitVec.ofNat 64 riscvValidateCall := by
    change u.pc + 18#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := validate_edge (base := base) (s := validateReady u) site
  obtain ⟨q2,q10,q11,q9,q18,q20,q21,qz,qs⟩ := regs_validate (base := base) (s := s) (n := n) stack r0 comm r1 r2
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  exact ⟨⟨edge.1,
    (preserve_validate (validateReady u) 2#5 (by decide)).trans q2,
    (preserve_validate (validateReady u) 10#5 (by decide)).trans q10,
    (preserve_validate (validateReady u) 11#5 (by decide)).trans q11⟩,edge.2.2,edge.2.1,
    (preserve_validate (validateReady u) 18#5 (by decide)).trans q9,
    (preserve_validate (validateReady u) 19#5 (by decide)).trans q18,
    (preserve_validate (validateReady u) 21#5 (by decide)).trans q20,
    (preserve_validate (validateReady u) 22#5 (by decide)).trans q21,
    (preserve_validate (validateReady u) 23#5 (by decide)).trans qz,
    (preserve_validate (validateReady u) 9#5 (by decide)).trans qs⟩

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
