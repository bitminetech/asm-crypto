import Proofs.KzgBatchInverse.X86Grants

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)




open Crypto.Poly1305.X86_64 (localAccesses execute_append loadWord saveWord load_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem trace_cat (a b : List Instr) (s : Cpu) :
    parentTrace (a ++ b) s = parentTrace a s ++ parentTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, parentTrace, execute, List.foldl_cons, ih]

structure SameCopy (k : Transfer) (s t : Cpu) : Prop where
  ls : s.ms = none
  lt : t.ms = none
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  out : k = .output → s.regs.get .r15 = t.regs.get .r15

variable {k : Transfer} {s t : Cpu}

theorem SameCopy.advance (h : SameCopy k s t) (off : Val) (len : Nat) :
    SameCopy k (execute (oneWord k off len) s) (execute (oneWord k off len) t) := by
  rw [move_effect _ _ _ _ h.ls,move_effect _ _ _ _ h.lt]
  exact ⟨h.ls,h.lt,congrArg (· + stepSize k len) h.pc,h.sp,h.out⟩

theorem SameCopy.word (h : SameCopy k s t) (off : Val) (len : Nat) :
    parentTrace (oneWord k off len) s = parentTrace (oneWord k off len) t := by
  have out := h.out
  have sp := h.sp
  have pc := h.pc
  cases k <;> simp only [oneWord,parentTrace,observes_eq] <;>
    rw [load_word_effect _ _ _ _ _ h.ls,load_word_effect _ _ _ _ _ h.lt] <;>
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,saveWord,
      Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,sp,pc,out]

theorem SameCopy.block (h : SameCopy k s t) :
    parentTrace (copyBlock k) s = parentTrace (copyBlock k) t := by
  have b := h.advance 0#64 4
  have c := b.advance 8#64 5
  have d := c.advance 16#64 5
  simp only [copyBlock,trace_cat,execute_append]
  rw [h.word,b.word,c.word,d.word]

theorem block_length (k : Transfer) (s : Cpu) : (parentTrace (copyBlock k) s).length = 8 := by
  cases k <;> rfl

end Crypto.Kzg.BatchInverse.X86_64
