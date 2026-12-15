import Proofs.BlsAggregateKeys.X86Prefix
import Proofs.BlsG1Mul.X86OneCopyGrants

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

private theorem word_grant (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ x ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

theorem copy_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ReadWord a (address s 280)) (write : WriteWord a (address s (-8))) :
    DataGrants a repeatWord s := by
  refine ⟨⟨[⟨false,address s 280,8⟩],?_,word_grant _ false _ read⟩,
    ⟨[⟨true,address s (-8),8⟩],?_,word_grant _ true _ write⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,address,indexAt,Ea.addr,Ea.offset,Scale.toVal,Size.bytes,BitVec.add_assoc]
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,address,indexAt,Ea.addr,Ea.offset,
      Regs.get_set_ne,Scale.toVal,Size.bytes,BitVec.add_assoc]

def transferTrace (s : Cpu) : Nat → List Event
  | 0 => []
  | n+1 => transferTrace s n ++ parentTrace repeatWord (copied s n)

private theorem offsets (n : Fin 18) :
    BitVec.ofNat 64 (18 - n.val) * 8#64 + (-8#64) = BitVec.ofNat 64 (8 * (17 - n.val)) ∧
    BitVec.ofNat 64 (18 - n.val) * 8#64 + 280#64 = 288#64 + BitVec.ofNat 64 (8 * (17 - n.val)) := by
  revert n;decide +kernel

theorem transfer_path (base : Val) (a : Authority) (s : Cpu)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a)
    (pc : s.rip = base + 262#64)
    (rights : ∀ i < 18, ReadWord a (src s + BitVec.ofNat 64 (8 * i)) ∧
      WriteWord a (dst s + BitVec.ofNat 64 (8 * i)))
    (proved : ∀ i ≤ 18, Copied s (copied s i) i) (n : Nat) (bound : n ≤ 18) :
    LinkedReplay (mainFamily base) a s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have path := ih (by omega)
    have p := proved n (by omega)
    have atLoop : (copied s n).rip = base + 262#64 := by
      rw [p.pc,if_neg (by omega : n ≠ 18),pc]
    have read : address (copied s n) 280 = src s + BitVec.ofNat 64 (8 * (17 - n)) := by
      rw [address,p.stack,p.index,src,dst,BitVec.add_assoc,BitVec.add_assoc]
      exact congrArg (s.regs.get .rsp + ·) (offsets ⟨n,by omega⟩).2
    have write : address (copied s n) (-8) = dst s + BitVec.ofNat 64 (8 * (17 - n)) := by
      rw [address,p.stack,p.index,BitVec.add_assoc]
      exact congrArg (s.regs.get .rsp + ·) (offsets ⟨n,by omega⟩).1
    have allowed := rights (17-n) (by omega)
    have grants := copy_grants (copied s n) a p.live (read.symm ▸ allowed.1) (write.symm ▸ allowed.2)
    exact path.append (fragment_replay copy_sites.2 atLoop (path.keeps_code ⟨auth.code,auth.separate⟩ code)
      auth grants (proved _ bound).live)

end Crypto.BlsAggregateKeys.X86_64
