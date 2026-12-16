import Proofs.KzgEvaluate.X86Literal
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem Running.accAddress (r : Running c s) : s.regs.get .rsp + 40#64 = (acc c.frame).base := by
  rw [r.regs.stack];rfl

open Crypto.Poly1305.X86_64 (saveWord save_word_effect storeImmediate store_immediate_effect localAccesses)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord word_grant zeroStatus zero_status_step)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem exponent_shape : exponent = [storeImmediate .rsp 40 4096 9, storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9, storeImmediate .rsp 64 0 9] := by decide +kernel

theorem reciprocal_shape : reciprocal = [zeroStatus,saveWord .rsp 40 .rax 5,saveWord .rsp 48 .rax 5,
      saveWord .rsp 56 .rax 5,⟨.mov .d (.reg .rax) (.imm 1#64),5⟩,
      ⟨.shift .shl .q (.reg .rax) (.imm8 52#8),4⟩,saveWord .rsp 64 .rax 5] := by decide +kernel

theorem literal_grants (s : Cpu) (auth : Authority) (b : Bool) (live : s.ms = none)
    (w : ∀ j < 4, WriteWord auth (s.regs.get .rsp + 40#64 + BitVec.ofNat 64 (8*j))) :
    DataGrants auth (literalCode b) s := by
  cases b <;> simp only [literalCode,exponent_shape,reciprocal_shape,Bool.false_eq_true,if_false,if_true]
  all_goals first
  | refine ⟨⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 0 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 1 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 2 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 3 (by decide))⟩,trivial⟩
  | refine ⟨⟨[],rfl,by simp⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 0 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 1 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 2 (by decide))⟩,
    ⟨[],rfl,by simp⟩,
    ⟨[],rfl,by simp⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 3 (by decide))⟩,trivial⟩
  all_goals
    try simp (config := {decide := true}) (disch := first | exact live | decide) only
      [store_immediate_effect,zero_status_step,save_word_effect,step_mov_reg_imm,step_shift_reg_nonzero]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,storeImmediate,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem literal_public (s t : Cpu) (b : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    literalEvents b s = literalEvents b t ∧ (literalEvents b s).length ≤ 7 := by
  cases b <;> simp (config := {decide := true}) (disch := first | exact ls | exact lt | decide) only
    [literalEvents,literalCode,exponent_shape,reciprocal_shape,Bool.false_eq_true,if_false,if_true,
      parentTrace,observes_eq,store_immediate_effect,zero_status_step,save_word_effect,
      step_mov_reg_imm,step_shift_reg_nonzero]
  all_goals simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,storeImmediate,zeroStatus,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,sp]

end Crypto.Kzg.Evaluate.X86_64
