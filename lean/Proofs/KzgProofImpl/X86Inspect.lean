import Proofs.KzgProofImpl.X86Read
import Proofs.KzgEvaluate.X86CopyTrace
set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord WriteWord word_grant)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append loadWord saveWord load_word_effect)

open Crypto.Poly1305.X86_64 (lea_word_effect leaWord)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
open Crypto.ChaCha20.X86_64 (fromReg)

open Crypto.Kzg.Evaluate.X86_64 (trace_cat)

theorem probe_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (r : ReadWord a (s.regs.get .rcx)) : DataGrants a probeWord s := by
  refine ⟨⟨[⟨false,_,8⟩],?_,word_grant a false _ r⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes]

theorem start_grants (s : Cpu) (a : Authority) (r : ReadWord a (counter s)) :
    DataGrants a probeStart s := by
  refine ⟨⟨[⟨false,_,8⟩],?_,word_grant a false _ r⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,foldWord,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,counter]

theorem inspect_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (cnt : ReadWord a (counter s))
    (r : ∀ j < 4, ReadWord a (denominator s + BitVec.ofNat 64 (8*j)))
    : DataGrants a probe s := by
  rw [probe_code]
  simp only [data_grants_append]
  have w := first_probe s live
  have x := w.next
  have y := x.next
  have t := y.next
  refine ⟨start_grants _ _ cnt,probe_grants _ _ w.live ?_,probe_grants _ _ x.live ?_,
    probe_grants _ _ y.live ?_,probe_grants _ _ t.live ?_,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · rw [w.left]
    simpa only [BitVec.add_assoc,BitVec.add_zero,show (8 : Val) = 8#64 from rfl,BitVec.reduceAdd,BitVec.reduceOfNat, Nat.reduceMul] using r 0 (by decide)
  · rw [x.left]
    simpa only [BitVec.add_assoc,BitVec.add_zero,show (8 : Val) = 8#64 from rfl,BitVec.reduceAdd,BitVec.reduceOfNat, Nat.reduceMul] using r 1 (by decide)
  · rw [y.left]
    simpa only [BitVec.add_assoc,BitVec.add_zero,show (8 : Val) = 8#64 from rfl,BitVec.reduceAdd,BitVec.reduceOfNat, Nat.reduceMul] using r 2 (by decide)
  · rw [t.left]
    simpa only [BitVec.add_assoc,BitVec.add_zero,show (8 : Val) = 8#64 from rfl,BitVec.reduceAdd,BitVec.reduceOfNat, Nat.reduceMul] using r 3 (by decide)

theorem probe_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none)
    (x : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace probeWord s = parentTrace probeWord t := by
  simp only [probeWord,parentTrace,observes_eq,foldWord_effect _ l,foldWord_effect _ r]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,foldWord,loadWord,leaWord,fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,x]

theorem start_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none)
    (x : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace probeStart s = parentTrace probeStart t := by
  simp only [probeStart,parentTrace,observes_eq]
  rw [load_word_effect _ _ _ _ _ l,step_shift_reg_nonzero .shl .q _ _ (by exact l) (by decide),
    step_lea .q .rsi _ (by exact l) rfl,lea_word_effect _ .rcx .rsi _ _ (by exact l)]
  rw [load_word_effect _ _ _ _ _ r,step_shift_reg_nonzero .shl .q _ _ (by exact r) (by decide),
    step_lea .q .rsi _ (by exact r) rfl,lea_word_effect _ .rcx .rsi _ _ (by exact r)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,leaWord,zeroStatus,fromReg,
    Ea.addr,Ea.offset,Size.bytes,pc,x]

theorem end_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none) :
    parentTrace probeEnd s = parentTrace probeEnd t := by
  simp only [probeEnd,parentTrace,observes_eq]
  rw [test_step _ l,test_step _ r]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,pc]

theorem inspect_public {s t : Cpu} (pc : s.rip = t.rip) (l : s.ms = none) (r : t.ms = none)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (x : denominator s = denominator t)
    :
    parentTrace probe s = parentTrace probe t ∧ (parentTrace probe s).length ≤ 30 := by
  refine ⟨?_,by rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel⟩
  simp only [probe_code,trace_cat]
  rw [start_public pc l r sp]
  have a := first_probe s l
  have b := first_probe t r
  rw [probe_public (by rw [a.pc,b.pc,pc]) a.live b.live
    (by rw [a.left,b.left,x])]
  rw [probe_public (by rw [a.next.pc,b.next.pc,pc]) a.next.live b.next.live
    (by rw [a.next.left,b.next.left,x])]
  rw [probe_public (by rw [a.next.next.pc,b.next.next.pc,pc]) a.next.next.live b.next.next.live
    (by rw [a.next.next.left,b.next.next.left,x])]
  rw [probe_public (by rw [a.next.next.next.pc,b.next.next.next.pc,pc]) a.next.next.next.live b.next.next.next.live
    (by rw [a.next.next.next.left,b.next.next.next.left,x])]
  rw [end_public (by rw [a.next.next.next.next.pc,b.next.next.next.next.pc,pc]) a.next.next.next.next.live b.next.next.next.next.live]

end Crypto.Kzg.ProofImpl.X86_64
