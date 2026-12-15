import Proofs.BlsKeyCacheFill.X86Cycle
import Proofs.BlsG1Mul.X86OneCopyGrants

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

theorem word_grant (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ x ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq parent_trace_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

structure CopyRights (a : Authority) (d p : Val) (count : Nat) : Prop where
  read : ∀ i < count, ReadWord a (p + BitVec.ofNat 64 (8 * i))
  write : ∀ i < count, WriteWord a (d + BitVec.ofNat 64 (8 * i))

theorem copy_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ReadWord a (src s)) (write : WriteWord a (dst s)) :
    DataGrants a copyWord s := by
  refine ⟨⟨[⟨false,src s,8⟩],?_,word_grant _ false _ read⟩,
    ⟨[⟨true,dst s,8⟩],?_,word_grant _ true _ write⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,src,fromReg,Ea.addr,Ea.offset,Size.bytes]
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,dst,fromReg,Ea.addr,Ea.offset,
      Regs.get_set_ne,Size.bytes]

def copies (n : Nat) := (List.replicate n copyWord).flatten

theorem copies_succ (n : Nat) : copies (n+1) = copies n ++ copyWord := by
  simp only [copies,List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]

theorem copies_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    {size : Nat} (b : Buffers (dst s) (src s) size) (access : CopyRights a (dst s) (src s) size)
    (n : Nat) (fits : n ≤ size) : DataGrants a (copies n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [copies_succ,data_grants_append]
    have k := copy_prefix s live b.target b.source (.inr b.apart) n (by omega)
    exact ⟨ih (by omega),copy_grants _ _ k.live
      (by rw [copies,k.source];exact access.read n fits)
      (by rw [copies,k.target];exact access.write n fits)⟩

theorem copy_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (read : src s = src t) (write : dst s = dst t) :
    parentTrace copyWord s = parentTrace copyWord t := by
  simp only [src,dst] at read write
  simp only [copyWord,parentTrace,observes_eq]
  rw [step_mov_reg_mem .q .rax _ ls rfl,step_mov_reg_mem .q .rax _ lt rfl,
    step_mov_mem_reg .q _ .rax (by exact ls) rfl,step_mov_mem_reg .q _ .rax (by exact lt) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact ls),lea_reg _ .rcx .rcx 8 4 (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes,pc,read,write]

theorem copies_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (read : src s = src t) (write : dst s = dst t)
    {size : Nat} (b : Buffers (dst s) (src s) size)
    (n : Nat) (fits : n ≤ size) :
    parentTrace (copies n) s = parentTrace (copies n) t := by
  have d : Buffers (dst t) (src t) size := by rw [← read,← write];exact b
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := copy_prefix s ls b.target b.source (.inr b.apart) n (by omega)
    have h := copy_prefix t lt d.target d.source (.inr d.apart) n (by omega)
    rw [copies_succ,parent_trace_append,parent_trace_append,ih (by omega)]
    exact congrArg _ (copy_public _ _ k.live h.live (by rw [copies,k.pc,h.pc,pc])
      (by rw [copies,k.source,h.source,read]) (by rw [copies,k.target,h.target,write]))

end Crypto.BlsKeyCacheFill.X86_64
