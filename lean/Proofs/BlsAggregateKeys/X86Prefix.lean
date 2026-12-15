import Proofs.BlsAggregateKeys.X86Round
import Proofs.BlsG1Add.ARMInfinityMemory
import Proofs.X86_64.Memory64

set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregateKeys.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsG1Add.ARM64 (wordRegion storeWords storeWords_append stores_outside read_stores)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def copied (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => execute repeatWord (copied s n)

def inputWord (m : Arm64.Memory) (src : Val) (i : Fin 18) :=
  m.read64 (src + BitVec.ofNat 64 (8 * i.val))

def reverseWrites (v : Fin 18 → Val) : Nat → List (Fin 18 × Val)
  | 0 => []
  | n + 1 =>
    let i : Fin 18 := ⟨17 - n,by omega⟩
    reverseWrites v n ++ [(i,v i)]

theorem reverse_word (m : Arm64.Memory) (dst : Val) (v : Fin 18 → Val)
    (d : (pointRegion dst).Valid) (i : Fin 18) :
    (storeWords dst m (reverseWrites v 18)).read64 (dst + BitVec.ofNat 64 (8 * i.val)) = v i := by
  have once : ((reverseWrites v 18).map Prod.fst).Nodup := by
    change ((reverseWrites (fun _ => 0#64) 18).map Prod.fst).Nodup
    decide +kernel
  have hit : (i,v i) ∈ reverseWrites v 18 := by
    have shape : reverseWrites v 18 = (List.ofFn (fun j : Fin 18 => (j,v j))).reverse := by rfl
    rw [shape,List.mem_reverse,List.mem_ofFn]
    exact ⟨i,rfl⟩
  exact read_stores d m _ i _ once hit

def dst (s : Cpu) := s.regs.get .rsp
def src (s : Cpu) := dst s + 288#64

structure Copied (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = storeWords (dst s) (byteView s.mem)
    (reverseWrites (inputWord (byteView s.mem) (src s)) n)
  pc : t.rip = (if n = 18 then s.rip + 19#64 else s.rip)
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  key : t.regs.get .r12 = s.regs.get .r12
  count : t.regs.get .r13 = s.regs.get .r13
  index : t.regs.get .rcx = BitVec.ofNat 64 (18 - n)
  live : t.ms = none

private theorem counter (n : Fin 18) :
    (BitVec.ofNat 64 (18 - n.val) = 1#64 ↔ n.val + 1 = 18) ∧
    BitVec.ofNat 64 (18 - n.val) - 1#64 = BitVec.ofNat 64 (18 - (n.val + 1)) ∧
    BitVec.ofNat 64 (18 - n.val) * 8#64 + (-8#64) = BitVec.ofNat 64 (8 * (17 - n.val)) ∧
    BitVec.ofNat 64 (18 - n.val) * 8#64 + 280#64 = 288#64 + BitVec.ofNat 64 (8 * (17 - n.val)) := by
  revert n;decide +kernel

theorem copy_prefix (s : Cpu) (count : s.regs.get .rcx = 18#64) (live : s.ms = none)
    (target : canonical s.rip = true) (d : (pointRegion (dst s)).Valid)
    (r : (pointRegion (src s)).Valid) (sep : (pointRegion (dst s)).Disjoint (pointRegion (src s)))
    (n : Nat) (fits : n ≤ 18) : Copied s (copied s n) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,count,live⟩
  | succ n ih =>
    have old := ih (by omega)
    have atLoop : (copied s n).rip = s.rip := old.pc.trans (if_neg (by omega))
    obtain ⟨index,sp,out,key,rem,mem,pc,ok⟩ := repeat_effect (copied s n) old.live
      (by rwa [atLoop])
    obtain ⟨last,sub,dOff,sOff⟩ := counter ⟨n,by omega⟩
    refine ⟨?_,?_,sp.trans old.stack,out.trans old.output,key.trans old.key,
      rem.trans old.count,?_,ok⟩
    · let i : Fin 18 := ⟨17 - n,by omega⟩
      have dest : address (copied s n) (-8) = (wordRegion (dst s) i).base := by
        rw [address,old.stack,old.index,BitVec.add_assoc]
        exact congrArg (s.regs.get .rsp + ·) dOff
      have fromAddr : address (copied s n) 280 = src s + BitVec.ofNat 64 (8 * i.val) := by
        rw [address,old.stack,old.index,BitVec.add_assoc,src,BitVec.add_assoc]
        exact congrArg (s.regs.get .rsp + ·) sOff
      have fresh : (byteView (copied s n).mem).read64 (src s + BitVec.ofNat 64 (8 * i.val)) =
          inputWord (byteView s.mem) (src s) i := by
        rw [old.memory,inputWord]
        apply read64_eq_of_cells
        intro j
        apply stores_outside d
        intro hit
        apply sep _ ⟨hit,?_⟩
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact caller_region_contains_offset _ r _ (by change _ < 144; have := i.isLt;omega)
      rw [copied,mem,byteView_write64,byteView_read64,dest,fromAddr,fresh,old.memory,
        reverseWrites,storeWords_append]
      rfl
    · rw [copied,pc,atLoop,old.index]
      simp only [last]
    · rw [copied,index,old.index]; exact sub

end Crypto.BlsAggregateKeys.X86_64
