import Proofs.BlsG2Mul.X86StandardOneReplay
import Proofs.BlsG2Mul.Infinity

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append wordRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (CopyFacts oneWrites)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG2Add (wordAt)

theorem stores_eq (m : Arm64.Memory) (dst : Val) (v : Nat → Val) (n : Nat) (hn : n ≤ 6) :
    storeWords dst m (oneWrites v n) = writeWords m dst v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oneWrites, storeWords_append, ih (by omega)]
    simp only [storeWords,wordRegion,Crypto.BlsFp12Conjugate.slice,Nat.mod_eq_of_lt (by omega : n < 6),writeWords]
    <;> rfl

theorem InitSite.copy_memory {base : Val} {s t : Cpu} {k : InitSite} {second : Bool}
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (k.pos second))
    (facts : CopyFacts (execute (k.oneSetup second) s) t 6) :
    byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp + k.slot second)
      (wordAt (byteView s.mem) (InitSite.oneLiteral base)) 6 := by
  have setup := InitSite.one_setup base s k second live pc
  rw [facts.memory,stores_eq _ _ _ _ (by decide),setup.2.1]
  change writeWords (byteView (execute (k.oneSetup second) s).mem) _
    (wordAt (byteView (execute (k.oneSetup second) s).mem) ((execute (k.oneSetup second) s).regs.get .rcx)) 6 = _
  rw [setup.1,setup.2.2.2.2.1]

#print axioms InitSite.copy_memory
end Crypto.BlsG2Mul.Standard.X86_64
