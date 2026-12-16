import Proofs.KzgEvaluate.X86Search
import Proofs.KzgEvaluate.LiteralStore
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

def literalCode (b : Bool) := if b then reciprocal else exponent
def literalStart (b : Bool) := if b then site .factor + 5 else tickOut true
def literalNext (b : Bool) := startPC (if b then .finish else .power)
def wroteLiteral (b : Bool) (s : Cpu) := execute (literalCode b) s
def literalEvents (b : Bool) (s : Cpu) := parentTrace (literalCode b) s

open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect storeImmediate store_immediate_effect)
open Crypto.X86_64 (byteView_write64)

theorem literal_effect (s : Cpu) (b : Bool) (live : s.ms = none) :
    let t := wroteLiteral b s
    byteView t.mem = writeLimbs (byteView s.mem) (s.regs.get .rsp+40#64) (literalWords b) ∧
    t.rip = s.rip + (if b then 31#64 else 36#64) ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 := by
  cases b
  · have code : exponent = [storeImmediate .rsp 40 4096 9, storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9, storeImmediate .rsp 64 0 9] := by decide +kernel
    simp (disch := exact live) only [wroteLiteral,literalCode,Bool.false_eq_true,if_false,
      code,execute,List.foldl_cons,List.foldl_nil,store_immediate_effect]
    simp (config := {decide := true}) [literalWords,writeLimbs,wordAt,writeWords,byteView_write64,live,BitVec.add_assoc]
  · have code : reciprocal = [zeroStatus,saveWord .rsp 40 .rax 5,saveWord .rsp 48 .rax 5,
      saveWord .rsp 56 .rax 5,⟨.mov .d (.reg .rax) (.imm 1#64),5⟩,
      ⟨.shift .shl .q (.reg .rax) (.imm8 52#8),4⟩,saveWord .rsp 64 .rax 5] := by decide +kernel
    simp only [wroteLiteral,literalCode,if_true,code,execute,List.foldl_cons,List.foldl_nil]
    rw [zero_status_step _ live,save_word_effect _ _ 40 _ _ (by exact live),
      save_word_effect _ _ 48 _ _ (by exact live),save_word_effect _ _ 56 _ _ (by exact live),
      step_mov_reg_imm _ _ _ (by exact live),step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      save_word_effect _ _ 64 _ _ (by exact live)]
    simp (config := {decide := true}) [literalWords,writeLimbs,wordAt,writeWords,byteView_write64,live,
      Cpu.getReg,Flags.shiftCount,Value.writeView,Value.trunc,Size.mask,BitVec.add_assoc,
      Regs.get_set_same,Regs.get_set_ne]

end Crypto.Kzg.Evaluate.X86_64
