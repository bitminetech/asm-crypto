import Proofs.BlsPsi.ARMNormalizeSetup
import Proofs.BlsPsi.ARMCopyTrace
import Proofs.BlsPsi.ARMCoordinateValue

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canWrite)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted run_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget Copied)
open Crypto.BlsPsi2.ARM64 (zeroPair storeZeros zero_many Zeros)

def oneCopied (s : State) := runDecoded (List.replicate 3 copyPair).flatten (oneReady s)
def zeroStarted (s : State) := zeroReady (oneCopied s)
def normalized (s : State) := storeZeros (zeroStarted s) 3

structure NormalizeAccess (base : Address) (s : State) : Prop where
  lower : (copiedRegion (s.sp+192#64) 6).Valid
  upper : (copiedRegion (s.sp+240#64) 6).Valid
  constant : (oneArea base).Valid
  separate : (copiedRegion (s.sp+192#64) 6).Disjoint (oneArea base)
  adjacent : (copiedRegion (s.sp+192#64) 6).Disjoint (copiedRegion (s.sp+240#64) 6)
  read : ∀ i : Fin 6, s.mem.canRead ((oneArea base).base+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true
  writeLow : ∀ i : Fin 6, s.mem.canWrite (s.sp+192#64+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true
  writeHigh : ∀ i : Fin 6, s.mem.canWrite (s.sp+240#64+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true

theorem copy_one {base : Address} {s : State} (pc : s.pc = base+264#64) (access : NormalizeAccess base s) :
    Copied (oneReady s) (oneCopied s) 3 := by
  have args := one_arguments s pc
  apply copy_real_prefix
  · rw [args.2.2]; exact access.lower
  · rw [args.2.1]; exact access.constant
  · rw [args.2.2,args.2.1]; exact .inr access.separate
  · intro i; rw [args.1.mem,args.2.1]; exact access.read i
  · intro i; rw [args.1.mem,args.2.2]; exact access.writeLow i
  · decide

theorem zero_started_rights {base : Address} {s : State} (pc : s.pc = base+264#64) (access : NormalizeAccess base s) :
    ∀ (i : Nat), i < 6 → (zeroStarted s).mem.canWrite ((zeroStarted s).readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have one := one_arguments s pc
  have copy := copy_one pc access
  have zero := zero_arguments (oneCopied s)
  intro i fit
  change (zeroReady (oneCopied s)).mem.canWrite (pairTarget (zeroReady (oneCopied s)) + _) 8 = true
  rw [zero.1.mem,zero.2,copy.memory,copy.stack,one.1.sp,one.1.mem,one.2.1,one.2.2,copyWords,writeWords_canWrite]
  exact access.writeHigh ⟨i,fit⟩

def zeroWords : BlsFpNeg.Words := ⟨0,0,0,0,0,0⟩

structure Normalized (base : Address) (s t : State) : Prop where
  pc : t.pc = base+316#64
  sp : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem =
    BlsFpNeg.ARM64.writeWords
      (BlsFpNeg.ARM64.writeWords s.mem (s.sp+192#64) (BlsFpNeg.ARM64.readWords s.mem (oneArea base).base))
      (s.sp+240#64) zeroWords

theorem normalize_effect {base : Address} {s : State} (pc : s.pc = base+264#64) (access : NormalizeAccess base s) :
    Normalized base s (normalized s) := by
  have one := one_arguments s pc
  have copy := copy_one pc access
  have zero := zero_arguments (oneCopied s)
  have zeros : Zeros (zeroStarted s) (normalized s) 3 :=
    zero_many _ (zero_started_rights pc access) 3 (by decide)
  refine ⟨?_,zeros.sp.trans (zero.1.sp.trans (copy.stack.trans one.1.sp)),
    zeros.live.trans (zero.1.active.trans (copy.live.trans one.1.active)),?_⟩
  · rw [zeros.pc,show (zeroStarted s).pc = (zeroReady (oneCopied s)).pc from rfl,
      zero.1.pc,copy.pc,one.1.pc,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    bv_omega
  · have high : (zeroStarted s).readReg64 .x12 = s.sp+240#64 :=
      zero.2.trans (congrArg (·+240#64) (copy.stack.trans one.1.sp))
    rw [zeros.memory,high,show (zeroStarted s).mem = (zeroReady (oneCopied s)).mem from rfl,
      zero.1.mem,copy.memory,one.1.mem,one.2.1,one.2.2,copy_fields]
    rfl

end Crypto.BlsPsi.ARM64
