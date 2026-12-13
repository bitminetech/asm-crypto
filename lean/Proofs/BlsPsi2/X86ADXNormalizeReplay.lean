import Proofs.BlsPsi2.X86ADXNormalizeLoop
import Proofs.BlsPsi2.X86ADXThroughNeg

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (load store source read_step write_step)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses)

private theorem read_access (s : Cpu) (dst ptr : GPR) (disp : Val) (len : Nat) :
    localAccesses s (load dst ptr disp len) = some [⟨false,s.regs.get ptr+disp,8⟩] := by
  simp [localAccesses,load,source,fromReg,Ea.addr,Ea.offset,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

private theorem write_access (s : Cpu) (ptr src : GPR) (disp : Val) (len : Nat) :
    localAccesses s (store ptr src disp len) = some [⟨true,s.regs.get ptr+disp,8⟩] := by
  simp [localAccesses,store,source,fromReg,Ea.addr,Ea.offset,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

private theorem word_grant {a : Authority} {access : DataAccess}
    (h : ∀ p, DataByte access p → canonical p = true ∧ (if access.write then a.writable p else a.readable p)) :
    ∀ x ∈ [access], ∀ p, DataByte x p → canonical p = true ∧ (if x.write then a.writable p else a.readable p) :=
  fun _ member => (List.mem_singleton.mp member).symm ▸ h

def normaTrace (pc dst src : Val) (n : Nat) : List Event :=
  let offset := BitVec.ofNat 64 (8*n)
  let width := if n = 0 then 3 else 4
  [(pc,load .rax .rcx offset width,[⟨false,src+offset,8⟩]),
    (pc+BitVec.ofNat 64 width,andReg .rax .r12,[]),
    (pc+BitVec.ofNat 64 (width+3),store .rdx .rax offset width,[⟨true,dst+offset,8⟩])]

def zerosTrace (pc dst : Val) : List Event :=
  [(pc,store .rcx .rax 0 3,[⟨true,dst,8⟩]),(pc+3#64,advanceReg .rcx,[])]

def normalSchedule (pc dst src : Val) : Nat → List Event
  | 0 => []
  | n+1 => normalSchedule pc dst src n ++ normaTrace (pc+BitVec.ofNat 64 (normalBytes n)) dst src n

def clearSchedule (pc dst : Val) : Nat → List Event
  | 0 => []
  | n+1 => clearSchedule pc dst n ++ zerosTrace (pc+BitVec.ofNat 64 (7*n)) (dst+BitVec.ofNat 64 (8*n))

private theorem normal_packet (n : Fin 6) :
    checkPacket (283+normalBytes n.val) (normalizeWord n.val) = true ∧ straight (normalizeWord n.val) = true := by
  fin_cases n <;> decide +kernel

private theorem clear_packet (n : Fin 6) :
    checkPacket (356+7*n.val) zeroWord = true ∧ straight zeroWord = true := by
  fin_cases n <;> decide +kernel

private theorem normal_word_trace (s : Cpu) (n : Nat) (live : s.ms = none) :
    localTrace (normalizeWord n) s = normaTrace s.rip (s.regs.get .rdx) (s.regs.get .rcx) n := by
  simp only [normalizeWord,localTrace,normaTrace,read_access,Option.getD_some]
  rw [read_step _ _ _ _ _ live,and_effect _ .rax .r12 (by exact live),write_access]
  simp (config := {decide := true}) only [Crypto.BlsG1Add.X86_64.logicState,Regs.get_set_ne,
    BitVec.add_assoc,BitVec.ofNat_add,Option.getD_some]
  rfl

private theorem clear_word_trace (s : Cpu) (live : s.ms = none) :
    localTrace zeroWord s = zerosTrace s.rip (s.regs.get .rcx) := by
  unfold zeroWord zerosTrace
  simp only [localTrace,write_access,Option.getD_some,BitVec.add_zero]
  rw [write_step _ _ _ _ _ live]
  simp [advanceReg,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

private theorem normal_grants (s : Cpu) (a : Authority) (n : Nat) (live : s.ms = none)
    (read : ∀ p, DataByte ⟨false,s.regs.get .rcx+BitVec.ofNat 64 (8*n),8⟩ p → canonical p = true ∧ a.readable p)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rdx+BitVec.ofNat 64 (8*n),8⟩ p → canonical p = true ∧ a.writable p) :
    DataGrants a (normalizeWord n) s := by
  refine ⟨⟨_,read_access _ _ _ _ _,word_grant read⟩,⟨[],rfl,by simp⟩,⟨_,write_access _ _ _ _ _,?_⟩,trivial⟩
  rw [read_step _ _ _ _ _ live,and_effect _ .rax .r12 (by exact live)]
  simp (config := {decide := true}) only [Crypto.BlsG1Add.X86_64.logicState,Regs.get_set_ne]
  exact word_grant write

private theorem clear_grants (s : Cpu) (a : Authority)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rcx,8⟩ p → canonical p = true ∧ a.writable p) :
    DataGrants a zeroWord s := by
  refine ⟨⟨_,write_access _ _ _ _ _,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  apply word_grant
  intro p hit
  change DataByte ⟨true,s.regs.get .rcx+0#64,8⟩ p at hit
  rw [BitVec.add_zero] at hit
  exact write p hit

attribute [local irreducible] normMany in
theorem normalize_replay {base : Val} {s : Cpu} {a : Authority} (pc : s.rip = base+283#64)
    (code : loaded x86ShaInstructions base s) (entry : CodeAuthority x86ShaInstructions base a) (live : s.ms = none)
    (dst : (copiedRegion (s.regs.get .rdx) 6).Valid) (src : (copiedRegion (s.regs.get .rcx) 6).Valid)
    (sep : (copiedRegion (s.regs.get .rdx) 6).Disjoint (copiedRegion (s.regs.get .rcx) 6))
    (read : ∀ i < 6, ∀ p, DataByte ⟨false,s.regs.get .rcx+BitVec.ofNat 64 (8 * i),8⟩ p →
      canonical p = true ∧ a.readable p)
    (write : ∀ i < 6, ∀ p, DataByte ⟨true,s.regs.get .rdx+BitVec.ofNat 64 (8 * i),8⟩ p →
      canonical p = true ∧ a.writable p)
    (n : Nat) (fits : n ≤ 6) :
    LinkedReplay (wrapper base) a s (normalSchedule s.rip (s.regs.get .rdx) (s.regs.get .rcx) n) (normMany s n) := by
  induction n with
  | zero => rw [normMany]; exact .nil _
  | succ n ih =>
    let mid := normMany s n
    let index : Fin 6 := ⟨n,by omega⟩
    have old := ih (by omega)
    have p : Normalized s mid n := normalized_many s live dst src sep n (by omega)
    have now : mid.rip = base+BitVec.ofNat 64 (283+normalBytes n) := by
      rw [show mid.rip = _ from p.pc,pc,BitVec.ofNat_add,BitVec.add_assoc]
    have rdx := p.stable .rdx (by decide)
    have rcx := p.stable .rcx (by decide)
    have grants := normal_grants mid a n p.live (by rw [rcx]; exact read n (by omega)) (by rw [rdx]; exact write n (by omega))
    have c := normal_packet index
    have go := walk_local c.1 c.2 now (old.keeps_code entry code) entry grants (normal_word mid n p.live).live
    rw [normal_word_trace _ _ p.live,p.pc,rdx,rcx] at go
    rw [normMany]
    exact old.append go

attribute [local irreducible] zeroMany in
theorem clear_replay {base : Val} {s : Cpu} {a : Authority} (pc : s.rip = base+356#64)
    (code : loaded x86ShaInstructions base s) (entry : CodeAuthority x86ShaInstructions base a) (live : s.ms = none)
    (zero : s.regs.get .rax = 0#64)
    (write : ∀ i < 6, ∀ p, DataByte ⟨true,s.regs.get .rcx+BitVec.ofNat 64 (8 * i),8⟩ p →
      canonical p = true ∧ a.writable p)
    (n : Nat) (fits : n ≤ 6) :
    LinkedReplay (wrapper base) a s (clearSchedule s.rip (s.regs.get .rcx) n) (zeroMany s n) := by
  induction n with
  | zero => rw [zeroMany]; exact .nil _
  | succ n ih =>
    let mid := zeroMany s n
    let index : Fin 6 := ⟨n,by omega⟩
    have old := ih (by omega)
    have p : Cleared s mid n := cleared_many s live zero n
    have now : mid.rip = base+BitVec.ofNat 64 (356+7*n) := by
      rw [show mid.rip = _ from p.pc,pc,BitVec.ofNat_add,BitVec.add_assoc]
    have grants := clear_grants mid a (by rw [p.next]; exact write n (by omega))
    have c := clear_packet index
    have go := walk_local c.1 c.2 now (old.keeps_code entry code) entry grants (written_zero mid p.zero p.live).live
    rw [clear_word_trace _ p.live,p.pc,p.next] at go
    rw [zeroMany]
    exact old.append go

end Crypto.BlsPsi2.X86_64.ADX
