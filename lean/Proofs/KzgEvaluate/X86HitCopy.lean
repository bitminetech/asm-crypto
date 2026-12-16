import Proofs.KzgEvaluate.X86Skip
import Proofs.KzgFrInverse.X86CopySupport
import Proofs.KzgBatchInverse.X86SeedTrace
import Proofs.BlsG1Neg.X86CopyMemory
namespace Crypto.Kzg.Evaluate.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect loadWord load_word_effect execute_append)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copy_byte_view)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord WriteWord word_grant events_eq)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append localAccesses)
open Crypto.Kzg.FrInverse.X86_64 (copy_trace copy_grants)

def polyAddr (s : Cpu) := (index s <<< 5) + s.regs.get .rbp
def hitStart : List Instr :=
  [loadWord .rsi .rsp 32 5,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩,
   leaWord .rcx .rsi 0 3,leaWord .rdx .rbx 0 3]

theorem hit_code : hitCopy = hitStart ++ copySequence 4 := by decide +kernel

structure HitStart (s t : Cpu) : Prop where
  stable : ∀ r : GPR, r ≠ .rsi → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 18#64
  live : t.ms = none
  mem : t.mem = s.mem
  left : t.regs.get .rcx = polyAddr s
  right : t.regs.get .rdx = s.regs.get .rbx

theorem first_hit (s : Cpu) (live : s.ms = none) : HitStart s (execute hitStart s) := by
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [hitStart,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_add_reg_reg .q _ _ (by exact live),lea_word_effect _ .rcx .rsi _ _ (by exact live),
    lea_word_effect _ _ _ _ _ (by exact live)]
  constructor
  · intro r a c d
    simp [Regs.get_set_ne,a,c,d,Ne.symm a,Ne.symm c,Ne.symm d]
  all_goals
    simp (config := {decide := true}) [polyAddr,index,counter,Cpu.getReg,Cpu.readMem,Flags.shiftCount,
      Flags.addResult,Value.writeView,Value.trunc,Size.mask,fullMask,live,BitVec.add_assoc,
      Regs.get_set_same,Regs.get_set_ne]

structure HitCopied (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 74#64
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rsi → r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r
  memory : byteView t.mem = Crypto.BlsG1Neg.copiedMemory 4 (byteView s.mem) (polyAddr s) (s.regs.get .rbx)

theorem hit_effect (s : Cpu) (live : s.ms = none) : HitCopied s (execute hitCopy s) := by
  have h := first_hit s live
  have t := copy_sequence 4 _ h.live
  rw [hit_code,execute_append]
  refine ⟨?_,t.live,fun r a b c d => (t.kept r d b c).trans (h.stable r a b c),?_⟩
  · rw [t.pc,h.pc,BitVec.add_assoc];rfl
  · rw [t.memory,h.mem,h.left,h.right,copy_byte_view]

theorem hit_grants (s : Cpu) (a : Crypto.Baseline.Authority) (live : s.ms = none)
    (cnt : ReadWord a (counter s))
    (r : ∀ j < 4, ReadWord a (polyAddr s + BitVec.ofNat 64 (8*j)))
    (w : ∀ j < 4, WriteWord a (s.regs.get .rbx + BitVec.ofNat 64 (8*j))) :
    DataGrants a hitCopy s := by
  have h := first_hit s live
  rw [hit_code,data_grants_append]
  refine ⟨⟨⟨[⟨false,_,8⟩],?_,word_grant a false _ cnt⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,copy_grants _ _ h.live ?_ ?_⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,counter]
  · rw [h.left]
    rintro i hi _ ⟨j,hj,rfl⟩
    exact r i hi j hj
  · rw [h.right]
    rintro i hi _ ⟨j,hj,rfl⟩
    exact w i hi j hj

theorem hit_start_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none)
    (x : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace hitStart s = parentTrace hitStart t := by
  simp only [hitStart,parentTrace,observes_eq]
  rw [load_word_effect _ _ _ _ _ l,step_shift_reg_nonzero .shl .q _ _ (by exact l) (by decide),
    step_add_reg_reg .q _ _ (by exact l),lea_word_effect _ .rcx .rsi _ _ (by exact l)]
  rw [load_word_effect _ _ _ _ _ r,step_shift_reg_nonzero .shl .q _ _ (by exact r) (by decide),
    step_add_reg_reg .q _ _ (by exact r),lea_word_effect _ .rcx .rsi _ _ (by exact r)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,leaWord,zeroStatus,fromReg,
    Ea.addr,Ea.offset,Size.bytes,pc,x]

theorem hit_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (x : polyAddr s = polyAddr t)
    (y : s.regs.get .rbx = t.regs.get .rbx) :
    parentTrace hitCopy s = parentTrace hitCopy t ∧ (parentTrace hitCopy s).length ≤ 30 := by
  refine ⟨?_,by rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel⟩
  have a := first_hit s l
  have b := first_hit t r
  rw [hit_code,trace_cat,trace_cat,hit_start_public pc l r sp,events_eq (copySequence 4),
    events_eq (copySequence 4),copy_trace _ _ a.live,copy_trace _ _ b.live,a.pc,b.pc,pc,
    a.left,b.left,x,a.right,b.right,y]

end Crypto.Kzg.Evaluate.X86_64
